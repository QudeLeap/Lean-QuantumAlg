/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Gate.Columns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Normal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Numerical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Result
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record.Read

/-!
# The actual complete multiplication record feeds its final native E clear

The following native child uses the actual returned Call Store. Every
normal path, original Call stage path, service state and incoming History
remains in the record. The full quantum output is the same original seed
with independently selected Y and N, without a live temporary E wrapper.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx)

/-- This is the actual complete Call return, retaining the preceding native normal path. -/
def normalCallReturned {services : ClassicalOracleModel} {History : Type}
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) :
    Blocks.Returned (services := services) physical .multiplication
      (History × (physical.native (services := services) (Chain.Normal.program capacity)).Path) :=
  returnedRecord physical
    (Record.stageBeforeLabel
      (physical.native (services := services) (Chain.Normal.program capacity))
      (physical.nativeRecord (services := services) (Chain.Normal.program capacity)) original) path

/-- Protected original input reads are retained by these very same real records. -/
lemma sparse_multiplication_normal_returned_read
    {services : ClassicalOracleModel} {History : Type}
    {shape : CShape} (observed : CInputRef ctx shape)
    (outputsFree : ∀ index, (physical.results.output index).key ∉ observed.storageKeys)
    (maskFree : physical.results.mask.key ∉ observed.storageKeys)
    (scratchFree : physical.scratch.key ∉ observed.storageKeys)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) :
    (normalCallReturned physical original path).1.read observed = original.1.read observed := by
  exact physical.completeRecord_read observed outputsFree maskFree scratchFree .multiplication
    (Record.stageBeforeLabel
      (physical.native (services := services) (Chain.Normal.program capacity))
      (physical.nativeRecord (services := services) (Chain.Normal.program capacity)) original) path

/-- The final native E toggle reads the actual full multiplication return Store. -/
def normalClearCallOperator {services : ClassicalOracleModel} {History : Type}
    (environment : (Control.model services).Environment) (Reference : Register)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) :
    HilbertOperator (ctx.register.prod Reference) :=
  (UnitaryOperator.prodTensor
      (physical.nativeOperator
        (Window.Enable.program capacity physical.stream physical.width physical.widthBound)
        environment (normalCallReturned physical original path).1)
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
    normalCallOperator physical environment Reference original path

private lemma clear_enabled_reference {services : ClassicalOracleModel}
    (environment : (Control.model services).Environment) (store : Store ctx)
    (state : Window.Raw capacity) {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        (physical.nativeOperator
          (Window.Enable.program capacity physical.stream physical.width physical.widthBound)
          environment store) (1 : UnitaryOperator Reference) :
            HilbertOperator (ctx.register.prod Reference))
      (Division.vector physical
        (Window.Enable.step capacity physical.stream physical.width physical.widthBound state)
        reference) = Division.vector physical state reference := by
  have actual := Division.native_reference physical
    (Window.Enable.program capacity physical.stream physical.width physical.widthBound)
    environment.quantum
    (Window.Enable.step capacity physical.stream physical.width physical.widthBound state)
    (Window.Enable.step capacity physical.stream physical.width physical.widthBound
      (Window.Enable.step capacity physical.stream physical.width physical.widthBound state))
    ((Window.Enable.program_realizes capacity physical.stream physical.width physical.widthBound
      environment.quantum).apply_encoded_ket _) reference
  rw [Window.Enable.step_step] at actual
  exact actual

/-- The actual normal, full measured multiplication and E clear return the independent seed. -/
lemma sparse_multiplication_normal_clear_call_reference
    (prime : (Arithmetic.Sparse.modulus params).Prime)
    (input numerator : Fin (2 ^ capacity)) (control work : Bool) (address : Window.Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    {services : ClassicalOracleModel} {History : Type}
    (environment : (Control.model services).Environment)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (seed : Window.Raw capacity) (outcome : Fin (2 ^ capacity))
    {Reference : Register} (reference : Reference.Index) :
    let initial := (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
      physical.inversionWithin input numerator (control, (false, work)), (address, 0))
    let selected := Window.Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound initial && !decide (input = 0)
    let final := (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
      physical.inversionWithin input
      (if selected then product params physical.within input numerator else numerator)
      (control, (selected, work)), (address, 0))
    HilbertOperator.applyVec
      (normalClearCallOperator (services := services) (History := History)
        physical environment Reference original
        (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
          physical.sameWires (Window.resultWord (Nat.le_refl capacity) .numerator) outcome seed))
      (Division.vector physical
        (Window.Enable.step capacity physical.stream physical.width physical.widthBound initial)
        reference) = NormalizedVector.invSqrt2 ^ capacity •
          Division.vector physical final reference := by
  intro initial selected final
  let path := physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
    physical.sameWires (Window.resultWord (Nat.le_refl capacity) .numerator) outcome seed
  have first := sparse_multiplication_normal_call_reference physical prime input numerator
    control work address inputBound numeratorBound environment original seed outcome reference
  dsimp only at first
  rw [sparse_multiplication_normal_result_label] at first
  have last := clear_enabled_reference (Reference := Reference) physical environment
    (normalCallReturned physical original path).1 final reference
  have complete := HilbertOperator.applyVec_two first (last.trans (one_smul ℂ _).symm)
  simpa only [normalClearCallOperator, path, initial, mul_one] using complete

end
end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
