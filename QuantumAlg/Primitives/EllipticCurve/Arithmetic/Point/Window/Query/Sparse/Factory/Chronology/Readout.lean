/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Saved.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Store

/-! # The measured sparse inverse preserves the original stored inputs -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence.BankScopeProgramData Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma outcome_store_preserves_input {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports ctx totalBits active) (store : Store ctx) (outcome : Bits active)
    {shape : CShape} (input : CInputRef ctx shape)
    (free : ∀ index, (ports.output index).key ∉ input.storageKeys) :
    (outcomeStore active ports store outcome).read input = store.read input := by
  induction active generalizing store with
  | zero => rfl
  | succ active ih =>
    rcases outcome with ⟨head, tail⟩
    have tailFree : ∀ index, (ports.tail.output index).key ∉ input.storageKeys := by
      intro index
      rw [Ports.tail_output]
      exact free index.succ
    refine (ih ports.tail (store.write (ports.measuredOutput 0)
      (.finite (headOutcome ports head))) tail tailFree).trans ?_
    exact Store.read_write_of_not_mem_storageKeys store (ports.measuredOutput 0)
      (.finite (headOutcome ports head)) input
      (fun written => free 0 ((ports.measuredOutput_key 0) ▸ written))

private lemma recorded_matrix_zero_at {R : Register}
    {Original Result Outcomes : Type} [Fintype Original] [Fintype Outcomes]
    (record : Original → Outcomes → Result)
    (operator : Original → Outcomes → HilbertOperator R)
    (blocks : Original → HilbertOperator R) (result : Result)
    (absent : ∀ original outcome, record original outcome = result → blocks original = 0) :
    recordedReadoutMatrices record operator blocks result = 0 := by
  classical
  unfold recordedReadoutMatrices
  apply Finset.sum_eq_zero
  intro original _
  apply Finset.sum_eq_zero
  intro outcome _
  by_cases same : record original outcome = result
  · simp only [ite_eq_left same, absent original outcome same, mul_zero, zero_mul]
  · exact ite_eq_right same

private lemma density_matrix_zero_of_no_mass {R : Register} (block : DensityOperator R)
    (negative : ¬ 0 < block.mass) : block.matrix = 0 :=
  (congrArg DensityOperator.matrix (block.eq_zero_of_mass_eq_zero
    (le_antisymm (le_of_not_gt negative) block.mass_nonneg))).trans DensityOperator.zero_matrix

private lemma density_no_mass_of_matrix_zero {R : Register} (block : DensityOperator R)
    (empty : block.matrix = 0) : ¬ 0 < block.mass := by
  have densityZero : block = DensityOperator.zero R :=
    DensityOperator.ext (empty.trans DensityOperator.zero_matrix.symm)
  rw [densityZero, DensityOperator.zero_mass]
  exact lt_irrefl _

private lemma recorded_matrices_supported {Register : QuantumAlg.Register}
    {Original Result Outcomes : Type} [Fintype Original] [Fintype Result] [Fintype Outcomes]
    (state : ExecutionState Original Register) (finished : ExecutionState Result Register)
    (record : Original → Outcomes → Result)
    (operator : Original → Outcomes → HilbertOperator Register)
    (formula : ∀ result, (finished.block result).matrix =
      recordedReadoutMatrices record operator (fun old => (state.block old).matrix) result)
    (before : Original → Prop) (after : Result → Prop)
    (preserved : ∀ old outcome, before old → after (record old outcome))
    (supported : ∀ old, 0 < (state.block old).mass → before old) :
    ∀ result, 0 < (finished.block result).mass → after result := by
  intro result positive
  by_contra invalid
  refine density_no_mass_of_matrix_zero (finished.block result)
    ((formula result).trans (recorded_matrix_zero_at record operator _ result ?_)) positive
  intro original outcome same
  exact density_matrix_zero_of_no_mass (state.block original)
    (fun mass => invalid (same ▸ preserved original outcome (supported original mass)))

private lemma recorded_matrices_read_support {ctx : RuntimeCtx .quantum}
    {Reference : Register} {shape : CShape} (read : CInputRef ctx shape)
    (valid : shape.Value → Prop) {H J Outcomes : Type}
    [Fintype H] [Fintype J] [Fintype Outcomes]
    (state : State ctx Reference H) (finished : State ctx Reference J)
    (record : Store ctx × H → Outcomes → Store ctx × J)
    (operator : Store ctx × H → Outcomes → HilbertOperator (ctx.register.prod Reference))
    (formula : ∀ result, (finished.block result).matrix =
      recordedReadoutMatrices record operator (fun old => (state.block old).matrix) result)
    (preserved : ∀ old outcome, (record old outcome).1.read read = old.1.read read)
    (supported : ReadSupport state read valid) : ReadSupport finished read valid :=
  recorded_matrices_supported state finished record operator formula
    (fun original => valid (original.1.read read)) (fun returned => valid (returned.1.read read))
    (fun old outcome => (congrArg valid (preserved old outcome)).mpr) supported

private lemma actual_inverse_preserves_reads {ctx : RuntimeCtx .quantum}
    {totalBits active : Nat} (ports : Ports ctx totalBits active)
    {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    {shape : CShape} (read : CInputRef ctx shape) (valid : shape.Value → Prop)
    (free : ∀ index, (ports.output index).key ∉ read.storageKeys)
    (supported : ReadSupport state read valid) :
    ReadSupport (((liftedInverse (operations := BitWord.model) (services := services)
      (allowAllocation := true) ports).execute environment Reference state)) read valid := by
  let record := inverseStoreRecord (operations := BitWord.model) (services := services) ports
  refine recorded_matrices_read_support read valid state _
    (Instrument.retainedRecord record)
    (fun original outcome => sourceWindowKraus ports Reference original.1 outcome)
    (inverse_readout_matrix ports environment state) ?_ supported
  intro prior outcome
  change (record prior.1 outcome).1.read read = prior.1.read read
  rw [inverseStoreRecord_store]
  exact outcome_store_preserves_input ports prior.1 outcome read free

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
