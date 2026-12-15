/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Seed.Program

/-!
# Chronological records of the stored-modulus seed load and parallel correction

Each copied bit uses its actual native output path and current Store. The
parallel correction reads the Store returned by those same writes. The full
execution equation retains every Reference correlation, classical block,
hidden service state, incoming history and actual branch path.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed

noncomputable section

open Execution ClassicalRoutines ClassicalWorkspace Gate.ClassicalMask

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

section Classical

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

/-- The path contains each real native write, including both writes of the constant one. -/
def loadLeafRecord (w : Nat) (input : CInputRef ctx (.unsignedWord (w + 1)))
    (output : CWriteRef ctx .bit) (index : Fin 4) (store : Store ctx) :
    Store ctx × (loadLeaf (model := model) w input output index).Path := by
  unfold loadLeaf
  split_ifs with small present
  · exact CounterDispatch.Native.step (model := model) (allowAllocation := false)
      (BitWidth.Size.copyOp w input output (⟨index.val, present⟩ : Fin (w + 1)).rev) store
  · exact CounterDispatch.Native.step (model := model) (allowAllocation := false)
      (BitWidth.Size.clearBitOp output) store
  · exact Circuit.sequenceStoreRecord
      (CounterDispatch.Native.leaf (model := model) (allowAllocation := false)
        (BitWidth.Size.clearBitOp output))
      (CounterDispatch.Native.leaf (model := model) (allowAllocation := false)
        (BitWidth.Size.invertFoundOp output))
      (CounterDispatch.Native.step (model := model) (BitWidth.Size.clearBitOp output))
      (CounterDispatch.Native.step (model := model) (BitWidth.Size.invertFoundOp output)) store

omit [BitWord.Selected model] in
private lemma execute_of_record_heq
    (circuit target : Circuit model ctx ctx false) (same : circuit = target)
    (record : Store ctx → Store ctx × circuit.Path)
    (targetRecord : Store ctx → Store ctx × target.Path)
    (records : ∀ store, HEq (record store) (targetRecord store))
    (environment : model.Environment)
    (targetEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)),
      target.execute environment Reference state = state.mapClassical fun entry =>
        let result := targetRecord entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    circuit.execute environment Reference state = state.mapClassical fun entry =>
      let result := record entry.1
      (result.1, (entry.2.1, (entry.2.2, result.2))) := by
  cases same
  refine (targetEquation Reference state).trans ?_
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  rw [eq_of_heq (records entry.1)]

/-- Every leaf preserves the full quantum block and records its actual Store update. -/
lemma loadLeaf_execute (w : Nat) (input : CInputRef ctx (.unsignedWord (w + 1)))
    (output : CWriteRef ctx .bit) (index : Fin 4) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (loadLeaf (model := model) w input output index).execute environment Reference state =
      state.mapClassical fun entry =>
        let result := loadLeafRecord (model := model) w input output index entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2))) := by
  by_cases small : index.val < 3
  · by_cases present : index.val < w + 1
    · let op := BitWidth.Size.copyOp w input output
        (⟨index.val, present⟩ : Fin (w + 1)).rev
      refine execute_of_record_heq (loadLeaf w input output index)
        (CounterDispatch.Native.leaf op) ?_
        (loadLeafRecord w input output index) (CounterDispatch.Native.step op) ?_
        environment ?_ Reference state
      · simp only [loadLeaf, ite_eq_left small, dite_eq_left present, op]
      · intro store
        simp only [loadLeafRecord, dite_eq_left small, dite_eq_left present,
          eq_mpr_eq_cast, cast_cast]
        exact cast_heq _ _
      · intro reference history _ current
        exact CounterDispatch.Native.leaf_execute op environment reference current
    · refine execute_of_record_heq (loadLeaf w input output index)
        (CounterDispatch.Native.leaf (BitWidth.Size.clearBitOp output)) ?_
        (loadLeafRecord w input output index)
        (CounterDispatch.Native.step (BitWidth.Size.clearBitOp output)) ?_
        environment ?_ Reference state
      · simp only [loadLeaf, ite_eq_left small, dite_eq_right present]
      · intro store
        simp only [loadLeafRecord, dite_eq_left small, dite_eq_right present,
          eq_mpr_eq_cast, cast_cast]
        exact cast_heq _ _
      · intro reference history _ current
        exact CounterDispatch.Native.leaf_execute (BitWidth.Size.clearBitOp output)
          environment reference current
  · let first := CounterDispatch.Native.leaf (model := model) (allowAllocation := false)
      (BitWidth.Size.clearBitOp output)
    let second := CounterDispatch.Native.leaf (model := model) (allowAllocation := false)
      (BitWidth.Size.invertFoundOp output)
    let firstStep := CounterDispatch.Native.step (model := model) (allowAllocation := false)
      (BitWidth.Size.clearBitOp output)
    let secondStep := CounterDispatch.Native.step (model := model) (allowAllocation := false)
      (BitWidth.Size.invertFoundOp output)
    refine execute_of_record_heq (loadLeaf w input output index) (first.seq second) ?_
      (loadLeafRecord w input output index)
      (Circuit.sequenceStoreRecord first second firstStep secondStep) ?_
      environment ?_ Reference state
    · simp only [loadLeaf, ite_eq_right small, first, second]
    · intro store
      simp only [loadLeafRecord, dite_eq_right small, eq_mpr_eq_cast]
      exact cast_heq _ _
    · intro reference history _ current
      exact Circuit.execute_sequenceStoreRecord first second environment firstStep secondStep
        (fun reference {_} _ current =>
          CounterDispatch.Native.leaf_execute (BitWidth.Size.clearBitOp output)
            environment reference current)
        (fun reference {_} _ current =>
          CounterDispatch.Native.leaf_execute (BitWidth.Size.invertFoundOp output)
            environment reference current) reference current

/-- The same four actual leaf records are composed in their original increasing-index order. -/
def loadBitsRecord (w : Nat) (input : CInputRef ctx (.unsignedWord (w + 1)))
    (outputs : Fin 4 → CWriteRef ctx .bit) :
    Store ctx → Store ctx × (loadBits (model := model) w input outputs).Path :=
  Circuit.forRangeStoreRecord 4 (fun index => loadLeaf w input (outputs index) index)
    (fun index => loadLeafRecord w input (outputs index) index)

/-- The complete paid load has one actual chronological record on every input block. -/
lemma loadBits_execute (w : Nat) (input : CInputRef ctx (.unsignedWord (w + 1)))
    (outputs : Fin 4 → CWriteRef ctx .bit) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (loadBits (model := model) w input outputs).execute environment Reference state =
      state.mapClassical fun entry =>
        let result := loadBitsRecord (model := model) w input outputs entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2))) :=
  Circuit.execute_forRangeStoreRecord 4
    (fun index => loadLeaf (model := model) w input (outputs index) index) environment
    (fun index => loadLeafRecord (model := model) w input (outputs index) index)
    (fun index reference {_} _ current =>
      loadLeaf_execute w input (outputs index) index environment reference current) Reference state

end Classical

/-- The actual correction reads the actual loaded Store, retaining both genuine paths. -/
lemma body_execute {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (w : Nat) (input : CInputRef ctx (.unsignedWord (w + 1)))
    (target : OwnedTarget ctx 4) (cells : Cells ctx (copyShapes 4))
    (distinct : cells.Distinct)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (body (services := services) w input target cells distinct).execute
      environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (allocatedSelectedOperator target cells distinct environment.quantum
          (loadBitsRecord (model := .quantum AlgorithmGate.model .empty BitWord.model services)
            w input (workspaceBit cells) entry.1).1)
        (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          let copied := loadBitsRecord
            (model := .quantum AlgorithmGate.model .empty BitWord.model services)
            w input (workspaceBit cells) entry.1
          (copied.1, (entry.2.1, (entry.2.2,
            (copied.2, allocatedSelectedPath target cells distinct .empty BitWord.model
              services copied.1)))) := by
  change (Circuit.embed (allowAllocation := true) (ContextEmbedding.identity ctx)
    ((loadBits (model := .quantum AlgorithmGate.model .empty BitWord.model services)
      w input (workspaceBit cells)).seq
      (allocatedCorrection target cells distinct .empty BitWord.model services))).execute
        environment Reference state = _
  rw [Circuit.execute_identity_embed, Circuit.execute_seq, loadBits_execute,
    allocatedCorrection_execute_selected, ExecutionState.applyUnitary_mapClassical]
  simp only [State.mapHistory, ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed
