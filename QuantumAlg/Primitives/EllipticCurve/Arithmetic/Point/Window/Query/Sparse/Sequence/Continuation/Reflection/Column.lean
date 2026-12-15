/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Reflection.Sparse.Fast.Entry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.Label
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.Reference

/-!
# The actual four native instructions produce the original numerical next-query input

The same recorded operator acts at its real incoming Store beside an
arbitrary Reference. Its complete seeded output is the internally proved
finite reflection result. The original four native Unit paths and event
ledgers stay in the actual record and program owners.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx)

/-- The original full Reference column returns the actual complete numerical reflection output. -/
lemma controlled_reflection_output_column {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (store : Store ctx)
    (data : Finish.WordInputs params capacity)
    (Reference : Register) (reference : Reference.Index) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
      data.input data.numerator data.flags data.address
    let output := reflectionOutputInput physical data
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        (controlledReflectionOperator (services := services) physical environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (Call.Sparse.Division.vector physical initial (Reference := Reference) reference) =
      Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity output.seedWithin output.input
          output.numerator output.flags output.address) (Reference := Reference) reference := by
  intro initial output
  let enabled := Enable.step capacity physical.stream physical.width physical.widthBound initial
  let toggled := Chain.Normal.step capacity enabled
  let reflected := Reflection.Sparse.step params physical.within toggled
  have first := Call.Sparse.Division.native_reference (Reference := Reference) physical
    (Enable.program capacity physical.stream physical.width physical.widthBound)
    environment.quantum initial enabled
    ((Enable.program_realizes capacity physical.stream physical.width physical.widthBound
      environment.quantum).apply_encoded_ket initial) reference
  have second := Call.Sparse.Division.native_reference (Reference := Reference) physical
    (Chain.Normal.inverseProgram capacity) environment.quantum enabled toggled
    ((Chain.Normal.inverseProgram_realizes capacity environment.quantum).apply_encoded_ket enabled)
    reference
  have third := Reflection.Sparse.fastProgram_entry_reference physical data environment.quantum
    (Reference := Reference) reference
  have fourth := Call.Sparse.Division.native_reference (Reference := Reference) physical
    (Enable.program capacity physical.stream physical.width physical.widthBound)
    environment.quantum reflected (controlledReflectionStep physical initial)
    ((Enable.program_realizes capacity physical.stream physical.width physical.widthBound
      environment.quantum).apply_encoded_ket reflected) reference
  have joinedFirst := reference_pair_columns (Local := ctx.register) (Reference := Reference)
    _ _ _ _ _ first second
  have joinedSecond := reference_pair_columns (Local := ctx.register) (Reference := Reference)
    _ _ _ _ _ joinedFirst third
  have joined := reference_pair_columns (Local := ctx.register) (Reference := Reference)
    _ _ _ _ _ joinedSecond fourth
  have label := reflectionOutputInput_label physical data
  have transported := congrArg
    (fun current : Raw capacity =>
      Call.Sparse.Division.vector physical current (Reference := Reference) reference) label
  rw [controlledReflectionOperator_product, mul_assoc, mul_assoc]
  exact joined.trans transported

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
