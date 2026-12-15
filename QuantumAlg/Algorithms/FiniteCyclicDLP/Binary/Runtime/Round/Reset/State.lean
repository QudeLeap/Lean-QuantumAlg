/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Reset.Resources
import all QuantumAlg.Primitives.ZReset.Sequence.OperationModel
import all QuantumAlg.Primitives.ZReset.Sequence.Semantics
import all QuantumAlg.Primitives.ZReset.Sequence.Frame
import all QuantumAlg.Primitives.ZReset.Frame
import all QuantumAlg.Core.Execution.State.Pure

/-! # The same physical reset restores the full zero register for every retained history -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data
local instance (p : Prop) : Decidable p := Classical.propDecidable p

universe u

variable {G : Type u} [Group G] [Fintype G] (geometry : Geometry) {ctx : RuntimeCtx .quantum}
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2)
    (scratch : CWriteRef ctx (.finite 2))

local notation "reads" => ZReset.Bank.readouts qubits scratch
local notation "resetCode" => ZReset.sequence (allowAllocation := true)
  (resetRealizations geometry qubits) reads BitWord.model (ClassicalFiniteGroupOracle.model G)

/-- On the actually executed reset, the full local bank is zero and every external-reference
matrix coefficient is exactly the incoming partial trace. -/
lemma roundReset_complete_entry (environment : (geometry.model G).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((geometry.model G).HiddenState × History))
    (left right : ctx.quantumLayout.Basis) (leftRef rightRef : Reference.Index) :
    ((resetCode).execute environment Reference state).quantumMarginal.matrix
      (left, leftRef) (right, rightRef) =
      if left = ctx.quantumLayout.zeroLabel ∧ right = ctx.quantumLayout.zeroLabel then
        ∑ basis : ctx.register.Index,
          state.quantumMarginal.matrix (basis, leftRef) (basis, rightRef)
      else 0 := by
  let clear : (ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1))
      geometry.oracleModel .empty (ClassicalFiniteGroupOracle.model G)).Environment :=
    ⟨environment.quantum, environment.classical⟩
  have semantics := congrArg ExecutionState.quantumMarginal
    (ZReset.sequence_execute_operationModel (environment := clear)
      (allowAllocation := true) (resetRealizations geometry qubits) reads BitWord.model state)
  simp only [State.mapHistory_quantumMarginal] at semantics
  rw [semantics]
  exact ZReset.zReset_sequence_complete_entry (environment := clear)
    (allowAllocation := true) (resetRealizations geometry qubits) reads
    (ZReset.Bank.zResetBank_readouts_cover qubits scratch) state left right leftRef rightRef

/-- Every actual post-reset record is individually supported on the same local zero state. -/
lemma roundReset_block_zero (environment : (geometry.model G).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((geometry.model G).HiddenState × History))
    (record : Store ctx × ((geometry.model G).HiddenState × (History × (resetCode).Path))) :
    (StatePromise.pure (NormalizedVector.ket (R := ctx.register)
      ctx.quantumLayout.zeroLabel)).Holds
        ((((resetCode).execute environment Reference state).block record).marginalLeft) := by
  apply ExecutionState.block_pureKet_of_localMarginal
  apply StatePromise.statePromise_pureKet_of_row_support
  intro row different column
  rw [DensityOperator.marginalLeft_matrix]
  apply Finset.sum_eq_zero
  intro ref _
  rw [roundReset_complete_entry geometry qubits scratch (G := G) environment state]
  simp only [different, false_and, ite_false]


/-- Every fixed retained read preserves its own reference coefficient across the real reset. -/
lemma roundReset_retained_entry (environment : (geometry.model G).Environment)
    {shape : CShape} (observed : CInputRef ctx shape) (value : shape.Value)
    (separate : scratch.key ∉ observed.storageKeys)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((geometry.model G).HiddenState × History))
    (left right : ctx.quantumLayout.Basis) (leftRef rightRef : Reference.Index) :
    ((((resetCode).execute environment Reference state).filterClassical
      (fun entry => entry.1.read observed = value)).quantumMarginal.matrix
        (left, leftRef) (right, rightRef)) =
      if left = ctx.quantumLayout.zeroLabel ∧ right = ctx.quantumLayout.zeroLabel then
        ∑ basis : ctx.register.Index,
          (state.filterClassical
            (fun entry => entry.1.read observed = value)).quantumMarginal.matrix
              (basis, leftRef) (basis, rightRef)
      else 0 := by
  let clear : (ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1))
      geometry.oracleModel .empty (ClassicalFiniteGroupOracle.model G)).Environment :=
    ⟨environment.quantum, environment.classical⟩
  let seen (store : Store ctx) : Prop := store.read observed = value
  have erased := ZReset.sequence_execute_operationModel (environment := clear)
    (allowAllocation := true) (resetRealizations geometry qubits) reads BitWord.model state
  have filtered := congrArg (fun after : State ctx Reference ((geometry.model G).HiddenState ×
    History) => (after.filterClassical (fun entry => seen entry.1)).quantumMarginal) erased
  simp only [State.mapHistory, ZReset.filter_map, ExecutionState.mapClassical_quantumMarginal]
    at filtered
  change ((((resetCode).execute environment Reference state).filterClassical
    (fun entry => seen entry.1)).quantumMarginal.matrix (left, leftRef) (right, rightRef)) = _
  rw [filtered]
  exact ZReset.zReset_sequence_complete_read_entry (environment := clear)
    (allowAllocation := true) (resetRealizations geometry qubits) reads
    (ZReset.Bank.zResetBank_readouts_cover qubits scratch) observed (by
      intro item present
      rw [ZReset.Bank.zResetBank_readouts_key qubits scratch item present]
      exact separate) value state left right leftRef rightRef

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
