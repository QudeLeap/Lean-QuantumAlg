/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Quantum.Gate.Operands
public import QuantumAlg.Core.Execution.State
public import QuantumAlg.Core.Base.UnitaryCircuit
import all QuantumAlg.Core.Execution.Quantum.Gate.Operands
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Base.UnitaryCircuit
import all QuantumAlg.Core.Base.State.Density
import all QuantumAlg.Core.Base.Tensor.Certified
import all QuantumAlg.Core.Algorithm.ExecutionState

/-!
# Complete records of a native gate selected by actual stored operands

The fixed mode and the two actual words select only a token of the already
provided declaration. The same application owns the operator and event.
Complete Store, persistent service state, history and external Reference are
retained for arbitrary subnormalized inputs. No physical pair cell is allocated.
This is supporting semantics, not a Circuit instruction or a size theorem;
operand generation and any required controller operations remain separate code.
-/

namespace QuantumAlg.GateModel.Operands

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {gates : GateModel} {ctx : RuntimeCtx .quantum} {leftToken : Type}
    {numeratorWidth denominatorWidth : Nat}
    (operands : Operands gates ctx leftToken numeratorWidth denominatorWidth)
    {oracles : OracleModel} {operations : ClassicalOpModel} {service : ClassicalOracleModel}
    {Reference : Register} {History : Type} [Fintype History]

/-- Read both existing word encodings without subtraction, shifting, packing or allocation. -/
public def readWords (store : Store ctx) :
    Fin (2 ^ numeratorWidth) × Fin (2 ^ denominatorWidth) :=
  (⟨(store.read operands.numerator).toNat, (store.read operands.numerator).toNat_lt⟩,
   ⟨(store.read operands.denominator).toNat, (store.read operands.denominator).toNat_lt⟩)

/-- The numerator label is the actual retained cell value. -/
public lemma gateOperands_readWords_numerator (store : Store ctx) :
    CShape.Value.unsignedWord (operands.readWords store).1 = store.read operands.numerator := by
  cases stored : store.read operands.numerator with
  | unsignedWord value => simp only [readWords, stored, CShape.Value.toNat]

/-- The denominator label is the actual retained cell value. -/
public lemma gateOperands_readWords_denominator (store : Store ctx) :
    CShape.Value.unsignedWord (operands.readWords store).2 = store.read operands.denominator := by
  cases stored : store.read operands.denominator with
  | unsignedWord value => simp only [readWords, stored, CShape.Value.toNat]

/-- The placed native operator comes only from the original declaration and actual operands. -/
@[expose] public def localOperator (store : Store ctx) : UnitaryOperator ctx.register :=
  (operands.application (operands.readWords store)).operator

/-- Keep the exact Store, service state and history alongside the actual operand pair. -/
@[expose] public def record (entry : Store ctx × (service.HiddenState × History)) :
    Store ctx × (service.HiddenState ×
      (History × (Fin (2 ^ numeratorWidth) × Fin (2 ^ denominatorWidth)))) :=
  (entry.1, (entry.2.1, (entry.2.2, operands.readWords entry.1)))

omit [Fintype History] in
/-- Recording the selected token never identifies two distinct complete input records. -/
public lemma gateOperands_record_injective :
    Function.Injective (operands.record (service := service) (History := History)) := by
  intro left right same
  exact congrArg (fun value => (value.1, (value.2.1, value.2.2.1))) same

/-- Apply the same native gate to each complete classical block and record both actual words. -/
public def execute
    (state : State ctx Reference (service.HiddenState × History)) :
    State ctx Reference (service.HiddenState ×
      (History × (Fin (2 ^ numeratorWidth) × Fin (2 ^ denominatorWidth)))) :=
  (state.applyUnitary fun entry =>
    UnitaryOperator.prodTensor (operands.localOperator entry.1)
      (1 : UnitaryOperator Reference)).mapClassical operands.record

/-- Arbitrary complete subnormalized inputs retain their total mass. -/
public lemma gateOperands_execute_mass
    (state : State ctx Reference (service.HiddenState × History)) :
    (operands.execute state).mass = state.mass :=
  (ExecutionState.mapClassical_mass _ _).trans (ExecutionState.applyUnitary_mass _ _)

/-- Each actual selected record retains its entire quantum and reference density block. -/
public lemma gateOperands_execute_chosen_block
    (state : State ctx Reference (service.HiddenState × History))
    (entry : Store ctx × (service.HiddenState × History)) :
    (operands.execute state).block (operands.record entry) =
      DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor (operands.localOperator entry.1)
          (1 : UnitaryOperator Reference)) (state.block entry) := by
  apply DensityOperator.ext
  change (∑ original, if operands.record original = operands.record entry then
    (DensityOperator.applyUnitary
      (UnitaryOperator.prodTensor (operands.localOperator original.1)
        (1 : UnitaryOperator Reference)) (state.block original)).matrix else 0) = _
  simp only [(operands.gateOperands_record_injective (service := service)
    (History := History)).eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A different recorded pair cannot occur with the same actual complete input label. -/
public lemma gateOperands_execute_wrong_pair
    (state : State ctx Reference (service.HiddenState × History))
    (entry : Store ctx × (service.HiddenState × History))
    (word : Fin (2 ^ numeratorWidth) × Fin (2 ^ denominatorWidth))
    (different : word ≠ operands.readWords entry.1) :
    ((operands.execute state).block
      (entry.1, (entry.2.1, (entry.2.2, word)))).matrix = 0 := by
  change (∑ original, if operands.record original =
    (entry.1, (entry.2.1, (entry.2.2, word))) then _ else 0) = 0
  apply Finset.sum_eq_zero
  intro original _
  split
  next same =>
    have stores := congrArg
      (fun value : Store ctx × (service.HiddenState ×
        (History × (Fin (2 ^ numeratorWidth) × Fin (2 ^ denominatorWidth)))) =>
        value.1) same
    change original.1 = entry.1 at stores
    have words : operands.readWords original.1 = word :=
      congrArg (fun value => value.2.2.2) same
    exact False.elim (different (words.symm.trans (congrArg operands.readWords stores)))
  next => rfl

/-- Every output block uses the actual pair, including impossible recorded paths. -/
lemma gateOperands_execute_block
    (state : State ctx Reference (service.HiddenState × History))
    (entry : Store ctx × (service.HiddenState × History))
    (word : Fin (2 ^ numeratorWidth) × Fin (2 ^ denominatorWidth)) :
    (operands.execute state).block (entry.1, (entry.2.1, (entry.2.2, word))) =
      if word = operands.readWords entry.1 then
        DensityOperator.applyUnitary
          (UnitaryOperator.prodTensor (operands.localOperator entry.1)
            (1 : UnitaryOperator Reference)) (state.block entry)
      else DensityOperator.zero _ := by
  by_cases same : word = operands.readWords entry.1
  · subst word
    rw [ite_eq_left rfl]
    exact operands.gateOperands_execute_chosen_block state entry
  · rw [ite_eq_right same]
    apply DensityOperator.ext
    exact operands.gateOperands_execute_wrong_pair state entry word same

/-- Every complete selected block has the same mass as its actual incoming block. -/
public lemma gateOperands_execute_chosen_mass
    (state : State ctx Reference (service.HiddenState × History))
    (entry : Store ctx × (service.HiddenState × History)) :
    ((operands.execute state).block (operands.record entry)).mass =
      (state.block entry).mass := by
  rw [gateOperands_execute_chosen_block, DensityOperator.applyUnitary_mass]

omit [Fintype History] in
/-- Every original reference reads the same value in this actual complete record. -/
public lemma gateOperands_record_read (entry : Store ctx × (service.HiddenState × History))
    {shape : CShape} (input : CInputRef ctx shape) :
    (operands.record entry).1.read input = entry.1.read input := rfl

private lemma local_reference_block {R Reference : Register} (operator : UnitaryOperator R)
    (state : DensityOperator (Register.prod R Reference))
    (left right : R.Index) (refLeft refRight : Reference.Index) :
    (DensityOperator.applyUnitary
      (UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference)) state).matrix
      (left, refLeft) (right, refRight) =
    ((operator : HilbertOperator R) *
      state.matrix.submatrix (fun i => (i, refLeft)) (fun j => (j, refRight)) *
      (operator : HilbertOperator R).conjTranspose) left right := by
  simp only [DensityOperator.applyUnitary_matrix, Matrix.mul_apply,
    Matrix.conjTranspose_apply, UnitaryOperator.prodTensor_apply]
  change (∑ b : R.Index × Reference.Index,
    (∑ a : R.Index × Reference.Index,
      (operator left a.1 * (1 : HilbertOperator Reference) refLeft a.2) * state.matrix a b) *
      star (operator right b.1 * (1 : HilbertOperator Reference) refRight b.2)) = _
  simp [Fintype.sum_prod_type, Matrix.one_apply, apply_ite]

private lemma local_reference_entry {R Reference : Register} (operator : UnitaryOperator R)
    (state : DensityOperator (Register.prod R Reference)) (refLeft refRight : Reference.Index) :
    (∑ basis : R.Index,
      (DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference)) state).matrix
        (basis, refLeft) (basis, refRight)) =
      ∑ basis : R.Index, state.matrix (basis, refLeft) (basis, refRight) := by
  simp_rw [local_reference_block]
  exact DensityOperator.trace_unitary_conjugation operator
    (state.matrix.submatrix (fun i => (i, refLeft)) (fun j => (j, refRight)))

/-- Summing actual local records preserves every external-reference coherence and its mass. -/
public lemma gateOperands_execute_reference_entry
    (state : State ctx Reference (service.HiddenState × History))
    (refLeft refRight : Reference.Index) :
    (∑ basis : ctx.register.Index,
      (operands.execute state).quantumMarginal.matrix (basis, refLeft) (basis, refRight)) =
      ∑ basis : ctx.register.Index,
        state.quantumMarginal.matrix (basis, refLeft) (basis, refRight) := by
  rw [execute, ExecutionState.mapClassical_quantumMarginal]
  change (∑ basis : ctx.register.Index,
    (∑ entry : Store ctx × (service.HiddenState × History), (DensityOperator.applyUnitary
      (UnitaryOperator.prodTensor (operands.localOperator entry.1)
        (1 : UnitaryOperator Reference)) (state.block entry)).matrix)
          (basis, refLeft) (basis, refRight)) = _
  simp only [Matrix.sum_apply]
  rw [Finset.sum_comm]
  simp_rw [local_reference_entry]
  change (∑ entry, ∑ basis, (state.block entry).matrix (basis, refLeft) (basis, refRight)) =
    ∑ basis, (∑ entry, (state.block entry).matrix) (basis, refLeft) (basis, refRight)
  simp only [Matrix.sum_apply]
  exact Finset.sum_comm

/-- The trace of the actual native application, with no independently supplied event. -/
@[expose] public def eventTrace (oracles : OracleModel) (operations : ClassicalOpModel)
    (service : ClassicalOracleModel)
    (words : Fin (2 ^ numeratorWidth) × Fin (2 ^ denominatorWidth)) :
    List (Resource.Event (.quantum gates oracles operations service)) :=
  (UnitaryCircuit.native (oracles := oracles) (operands.application words)).eventTrace
    operations service

/-- The emitted event comes from the same actual token as the unitary action. -/
public lemma gateOperands_eventTrace
    (words : Fin (2 ^ numeratorWidth) × Fin (2 ^ denominatorWidth)) :
    operands.eventTrace oracles operations service words =
      [.gate (gates.coordinate (operands.label words))] := by
  change [Resource.Event.gate (model := .quantum gates oracles operations service)
    ((operands.application words).coordinate)] = _
  rw [gateOperands_application_coordinate]

/-- Exactly one existing native occurrence is recorded. -/
public lemma gateOperands_eventTrace_length
    (words : Fin (2 ^ numeratorWidth) × Fin (2 ^ denominatorWidth)) :
    (operands.eventTrace oracles operations service words).length = 1 := by
  rw [gateOperands_eventTrace]
  rfl

/-- The native circuit and this support transition use the same placed operator. -/
public lemma gateOperands_localOperator_native (environment : oracles.Interpretation)
    (store : Store ctx) :
    operands.localOperator store =
      (UnitaryCircuit.native (oracles := oracles)
        (operands.application (operands.readWords store))).matrix environment :=
  (UnitaryCircuit.native_matrix environment
    (operands.application (operands.readWords store))).symm

end

end QuantumAlg.GateModel.Operands
