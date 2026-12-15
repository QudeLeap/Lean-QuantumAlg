/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Born
import all QuantumAlg.Core.Execution.Basis.Seeded.Allocation
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Selected.Execution
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.StoreMatrix
import all QuantumAlg.Core.Execution.Classical.Composition

/-!
# Selected declared short-DLP state with full store and reference

The parameter is read from the original classical store. The selected
model-owned query keeps that store and its complete external reference state.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (input : Input N)

variable {environment : (model N).Environment}

/-- The original unitary and complete Store accompany the real selected execution path. -/
lemma selected_execute (parameter : CInputRef base (ParameterShape N)) :
    ∃ record : Store (Native.context base noQuantum N) →
        Store (Native.context base noQuantum N) ×
          (selected base noQuantum N parameter).Path,
      Circuit.HasStoreUnitaryRecordOn (fun _ => True)
        (selected base noQuantum N parameter) record
        (StoredOperands.compatibleOperator base noQuantum N parameter environment)
        environment ∧
      ∀ store, (record store).1 = store :=
  StoredOperands.compatibleSelected_storeUnitaryRecord base noQuantum N parameter environment

/-- Read the historical observed parameter from the unchanged Store after the real execution. -/
def selectedObservation (parameter : CInputRef base (ParameterShape N))
    (store : Store (Native.context base noQuantum N)) :
    Σ _ : (ParameterShape N).Value, Unit :=
  ⟨store.read (Native.liftInput base noQuantum N parameter), ()⟩

/-- Projecting the true path to the old observation gives the exact joint-state equation. -/
lemma selected_observation_execute (parameter : CInputRef base (ParameterShape N))
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Native.context base noQuantum N) Reference
      ((model N).HiddenState × History)) :
    ((selected base noQuantum N parameter).execute environment Reference state).mapClassical
        (fun entry => (entry.1, (entry.2.1, (entry.2.2.1,
          selectedObservation base noQuantum N parameter entry.1)))) =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (StoredOperands.compatibleOperator base noQuantum N parameter environment entry.1)
        (1 : UnitaryOperator Reference)).mapClassical
          (fun entry => (entry.1, (entry.2.1, (entry.2.2,
            selectedObservation base noQuantum N parameter entry.1)))) := by
  obtain ⟨record, actual, keeps⟩ :=
    selected_execute base noQuantum N (environment := environment) parameter
  rw [actual Reference state (fun _ _ => trivial), ExecutionState.executionState_mapClassical_comp]
  exact ExecutionState.executionState_mapClassical_congr _ (funext fun entry => by
    simp only [Function.comp_apply, keeps])

/-- Each complete store retains its reference matrix and gains precisely the
declared short-DLP output vector selected by that store's parameter. -/
lemma selected_seed_entry (parameter : CInputRef base (ParameterShape N))
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Native.context base noQuantum N) Reference
      ((model N).HiddenState × History))
    (seeded : BasisSeeded.Holds
      (Native.context base noQuantum N).quantumLayout.zeroLabel state)
    (original : Store (Native.context base noQuantum N))
    (left right : (Native.context base noQuantum N).register.Index)
    (leftRef rightRef : Reference.Index) :
    (((selected base noQuantum N parameter).execute (sourceEnvironment input) Reference
      state).filterClassical
      (fun entry => entry.1 = original)).quantumMarginal.matrix
        (left, leftRef) (right, rightRef) =
      (ShortDLP.BornProbability.evolvedState (Native.encoding input)
        (parameterUnit (original.read (Native.liftInput base noQuantum N parameter)))
        (parameterTarget (original.read (Native.liftInput base noQuantum N parameter)))).normalized
          (Native.basisEquiv N (Native.nativeOracle_context_wires base noQuantum N) left) *
        (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal.matrix
          ((Native.context base noQuantum N).quantumLayout.zeroLabel, leftRef)
          ((Native.context base noQuantum N).quantumLayout.zeroLabel, rightRef) *
        star ((ShortDLP.BornProbability.evolvedState (Native.encoding input)
          (parameterUnit (original.read (Native.liftInput base noQuantum N parameter)))
          (parameterTarget
            (original.read (Native.liftInput base noQuantum N parameter)))).normalized
            (Native.basisEquiv N (Native.nativeOracle_context_wires base noQuantum N) right)) := by
  obtain ⟨record, actual, keeps⟩ := selected_execute base noQuantum N
    (environment := sourceEnvironment input) parameter
  rw [actual.preservingStore_matrix keeps state original]
  unfold StoredOperands.compatibleOperator
  refine (BasisSeeded.unitary_entry
    (Native.context base noQuantum N).quantumLayout.zeroLabel state seeded
    ((Native.declaredMember N (Native.nativeOracle_context_wires base noQuantum N)
      (original.read (Native.liftInput base noQuantum N parameter))).matrix (sourceEnvironment
        input).quantum)
    original left right leftRef rightRef).trans ?_
  rw [declared_member_zero_amplitude, declared_member_zero_amplitude]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
