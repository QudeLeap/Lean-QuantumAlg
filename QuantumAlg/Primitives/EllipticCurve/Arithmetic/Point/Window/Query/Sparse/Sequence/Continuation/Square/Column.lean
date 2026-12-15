/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Square.Target
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Enable
import all QuantumAlg.Core.Base.Gate.Columns

/-!
# The actual Enable and negative square at the independent complete label

Both operators are the literal native children on the same original bank.
All arithmetic preconditions are derived from the supplied seed internally.
The output is the same live-enable label at the finite X minus Y-squared
prediction, with every original selector, suffix and Reference retained.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.SubtractSquare

noncomputable section

open Execution EncodedBit

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) {services : ClassicalOracleModel}

/-- The real square consumes its actual enabled seed and returns the independent modular label. -/
lemma sparse_square_predicted_native_reference
    (environment : (Call.Control.model services).Environment) (store : Store ctx)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    {Reference : Register} (reference : Reference.Index) :
    let initial := Seed.seeded physical input numerator flags (address, 0)
    let selected := Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound initial
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor (physical.nativeOperator (program physical) environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (windowReferenceVector physical
        (Enable.step capacity physical.stream physical.width physical.widthBound initial)
        reference) =
      windowReferenceVector physical
        (Enable.step capacity physical.stream physical.width physical.widthBound
          (Seed.seeded physical (resultWord physical input numerator selected)
            numerator flags (address, 0))) reference := by
  intro initial selected
  have actual := sparse_square_enabled_seed_native_reference physical environment store
    input numerator flags address inputBound numeratorBound reference
  have label := sparse_square_enabled_seed_step physical input numerator flags address
    inputBound numeratorBound
  exact actual.trans (congrArg (fun state : Raw capacity =>
    windowReferenceVector physical state reference) label)

/-- The real paid Enable precedes this same square on the original complete input. -/
lemma sparse_enable_square_predicted_reference
    (environment : (Call.Control.model services).Environment) (store : Store ctx)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    {Reference : Register} (reference : Reference.Index) :
    let initial := Seed.seeded physical input numerator flags (address, 0)
    let selected := Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound initial
    HilbertOperator.applyVec
      ((UnitaryOperator.prodTensor (physical.nativeOperator (program physical) environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
      (UnitaryOperator.prodTensor
        (physical.nativeOperator
          (Enable.program capacity physical.stream physical.width physical.widthBound)
          environment store) (1 : UnitaryOperator Reference) :
            HilbertOperator (ctx.register.prod Reference)))
      (windowReferenceVector physical initial reference) =
      windowReferenceVector physical
        (Enable.step capacity physical.stream physical.width physical.widthBound
          (Seed.seeded physical (resultWord physical input numerator selected)
            numerator flags (address, 0))) reference := by
  intro initial selected
  exact HilbertOperator.applyVec_two_exact
    (original_enable_native_reference physical environment store initial reference)
    (sparse_square_predicted_native_reference physical environment store
      input numerator flags address inputBound numeratorBound reference)

end
end Query.Sparse.SubtractSquare
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
