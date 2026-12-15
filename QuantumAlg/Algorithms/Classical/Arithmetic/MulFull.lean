/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Classical.Arithmetic.MulFull.Program
import all QuantumAlg.Algorithms.Classical.Arithmetic.MulFull.Program
import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Algorithm.Borrowed
import all QuantumAlg.Core.Execution.Circuit.Restoration
import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Algorithm.RelationalLaws
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Core.Algorithm.ClassicalOp
import all QuantumAlg.Core.Execution.Store
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.Probability
import all QuantumAlg.Core.Execution.Borrowed.Preservation
import all QuantumAlg.Core.Algorithm.ExecutionState
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.Space
import all QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Util.Classical.Arithmetic

/-!
# Full-width classical multiplication

The endpoint allocates a result whose width is the sum of its operand widths
and executes one native multiplication instruction. Its complete output keeps
both the borrowed operands and the exact product. These classical arithmetic
semantics support the reversible-arithmetic setting of [VBE95,
9511018.tex:327-369]; its one native event is not a quantum gate count.
-/

namespace QuantumAlg.ClassicalEndpoints.Arithmetic.MulFull

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Independent full-width multiplication specification.

**Input.** An unsigned `leftWidth`-bit factor and an unsigned `rightWidth`-bit
factor. Every intrinsic pair is valid, including zero widths and correlated inputs.
**Output.** The exact product in `leftWidth + rightWidth` bits. The complete
manifest retains the borrowed input and the result.
**Resource budget.** One native classical `mulFull leftWidth rightWidth` event;
at most `2 * (leftWidth + rightWidth)` resident and `leftWidth + rightWidth`
auxiliary classical bits. No quantum systems or depth are needed.
**Success.** Exact multiplication holds with probability one, and the borrowed
input retains all joint correlations with any external reference.
**Source.** Classical arithmetic supporting the reversible multiplication in
[VBE95, 9511018.tex:327-369]; the native budget is independent of its gate costs.
-/
@[expose] public def problem (leftWidth rightWidth : Nat) :
    Problem (.classical BitWord.model .empty) (inputContext leftWidth rightWidth) (outputContext
      leftWidth rightWidth)
      (outputShape leftWidth rightWidth) where
  Witness := Unit
  valid := fun _ _ _ => True
  initialization := fun _ _ _ => True
  accepts := fun _ _ => accepts leftWidth rightWidth
  successLB := fun _ _ => ⟨1, le_rfl⟩
  states := fun _ _ => []
  resources :=
    { events := ResourcePool.singleton (.classicalOperation (.mulFull leftWidth rightWidth))
      resident := SpacePool.ofCounts [(.classicalBits, 2 * (leftWidth + rightWidth))]
      auxiliary := SpacePool.ofCounts [(.classicalBits, leftWidth + rightWidth)]
      codeSize := 3 }
  quantumTimeLimit := 0

private def finalStore (leftWidth rightWidth : Nat) (store : Execution.Store (inputContext
  leftWidth rightWidth)) :
    Execution.Store (outputContext leftWidth rightWidth) :=
  (store.pushRetained ⟨1⟩ (outputShape leftWidth rightWidth) (resultFresh leftWidth
    rightWidth)).applyOp (mulFullOp leftWidth rightWidth)

private lemma finalStore_result (leftWidth rightWidth : Nat) (store : Execution.Store
  (inputContext leftWidth rightWidth)) :
    (finalStore leftWidth rightWidth store).read (resultRead leftWidth rightWidth) =
      CShape.mulFull leftWidth rightWidth (store.read (inputRef leftWidth rightWidth)) := by
  change ((store.pushRetained ⟨1⟩ (outputShape leftWidth rightWidth) (resultFresh leftWidth
    rightWidth)).applyOp
    (mulFullOp leftWidth rightWidth)).read (.storage (mulFullOp leftWidth
      rightWidth).outputRef.toCStorageRef) = _
  rw [Execution.Store.read_applyOp_output]
  change CShape.mulFull leftWidth rightWidth
    ((store.pushRetained ⟨1⟩ (outputShape leftWidth rightWidth) (resultFresh leftWidth
      rightWidth)).read
      ((inputRef leftWidth rightWidth).underRetained ⟨1⟩ (outputShape leftWidth rightWidth)
        (resultFresh leftWidth rightWidth))) = _
  rw [Execution.Store.read_pushRetained_underRetained]

private lemma mulFull_arithmetic (leftWidth rightWidth : Nat)
    (input : (inputShape leftWidth rightWidth).Value) :
    (CShape.mulFull leftWidth rightWidth input).toNat =
      input.first.toNat * input.second.toNat := by
  cases input with
  | product left right =>
      cases left with
      | unsignedWord left =>
          cases right with
          | unsignedWord right =>
              exact ClassicalAlgorithms.MulFull.mulFull_eval_accepts
                { left := left, right := right }

private lemma finalStore_accepts (leftWidth rightWidth : Nat) (store : Execution.Store
  (inputContext leftWidth rightWidth)) :
    accepts leftWidth rightWidth store ((finalStore leftWidth rightWidth store).read (resultRead
      leftWidth rightWidth)) := by
  unfold accepts
  rw [finalStore_result]
  exact mulFull_arithmetic leftWidth rightWidth (store.read (inputRef leftWidth rightWidth))

private lemma actual_events (leftWidth rightWidth : Nat) (path : (code leftWidth
  rightWidth).Path) :
    (code leftWidth rightWidth).resourcePool path =
      ResourcePool.singleton (model := .classical BitWord.model .empty) (.classicalOperation
        (.mulFull leftWidth rightWidth)) := by
  change ResourcePool.ofList (model := .classical BitWord.model .empty) [.classicalOperation
    (.mulFull leftWidth rightWidth)] = _
  simp

private lemma actual_resident (leftWidth rightWidth : Nat)
    (path : (code leftWidth rightWidth).Path) :
    (code leftWidth rightWidth).peakResidentSpace path ≤
      (SpacePool.ofCounts [(.classicalBits, 2 * (leftWidth + rightWidth))]
        : SpacePool .classical) := by
  intro axis
  cases axis
  change Nat.max (leftWidth + rightWidth)
    (Nat.max (leftWidth + rightWidth + (leftWidth + rightWidth))
      (Nat.max (leftWidth + rightWidth + (leftWidth + rightWidth)) 0)) ≤
    2 * (leftWidth + rightWidth)
  simp only [Nat.max_zero, Nat.max_self]
  exact max_le (by omega) (by omega)

private lemma actual_auxiliary (leftWidth rightWidth : Nat)
    (path : (code leftWidth rightWidth).Path) :
    (code leftWidth rightWidth).peakAuxiliarySpace path ≤
      (SpacePool.ofCounts [(.classicalBits, leftWidth + rightWidth)] : SpacePool .classical) := by
  intro axis
  cases axis
  change Nat.max 0 (Nat.max (leftWidth + rightWidth)
    (Nat.max (leftWidth + rightWidth) 0)) ≤ leftWidth + rightWidth
  simpa only [Nat.max_zero, Nat.max_self, Nat.zero_max] using
    Nat.le_refl (leftWidth + rightWidth)

private def finalRecord (leftWidth rightWidth : Nat)
    (entry : Execution.Store (inputContext leftWidth rightWidth) ×
      ClassicalOracleModel.empty.HiddenState) :
    (algorithm leftWidth rightWidth).run.Record :=
  let retained := entry.1.pushRetained ⟨1⟩ (outputShape leftWidth rightWidth) (resultFresh
    leftWidth rightWidth)
  let result := BitWord.instructionStep
    (execution := .classical BitWord.model .empty) (mulFullOp leftWidth rightWidth) retained
  (result.1, (entry.2, (entry.1, ((), result.2))))

private lemma execution_eq_map (leftWidth rightWidth : Nat)
    (environment : (ExecutionModel.classical BitWord.model .empty).Environment)
    (Reference : Register)
    (state : ExecutionState
      (Execution.Store (inputContext leftWidth rightWidth) × ClassicalOracleModel.empty.HiddenState)
      (Register.prod (inputContext leftWidth rightWidth).register Reference)) :
    (algorithm leftWidth rightWidth).run.execute environment Reference state =
      state.mapClassical (finalRecord
      leftWidth rightWidth) := by
  simp only [algorithm, AlgorithmRun.execute, code, Circuit.execute_seq,
    Circuit.execute_retain, BitWord.bitWord_instruction_execute,
    Execution.State.mapHistory, ExecutionState.executionState_mapClassical_comp,
    Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

private lemma relational_distribution (leftWidth rightWidth : Nat)
    (environment : (ExecutionModel.classical BitWord.model .empty).Environment)
    {Reference : Register}
    (input : Execution.OracleInput .empty (inputContext leftWidth rightWidth) Reference) :
    (algorithm leftWidth rightWidth).relationalDistribution environment input =
      (input.state.toPMF input.normalized).map
        (fun entry => (entry.1, (finalStore leftWidth rightWidth entry.1).read (resultRead
          leftWidth rightWidth))) := by
  apply AlgorithmRun.relationalDistribution_eq_map_of_block_mass
    (algorithm leftWidth rightWidth).run environment input (finalRecord leftWidth rightWidth)
  intro record
  rw [execution_eq_map]

private lemma success_probability (leftWidth rightWidth : Nat)
    (environment : (ExecutionModel.classical BitWord.model .empty).Environment)
    {Reference : Register}
    (input : Execution.OracleInput .empty (inputContext leftWidth rightWidth) Reference) :
    (1 : ENNReal) ≤ ((algorithm leftWidth rightWidth).relationalDistribution
      environment input).toOuterMeasure
      {pair | accepts leftWidth rightWidth pair.1 pair.2} := by
  rw [relational_distribution]
  apply le_of_eq
  symm
  apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
  intro pair supported
  obtain ⟨store, _inputSupported, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
  exact finalStore_accepts leftWidth rightWidth store.1

private lemma restores_borrowed (leftWidth rightWidth : Nat)
    (environment : (ExecutionModel.classical BitWord.model .empty).Environment)
    {Reference : Register}
    (input : Execution.OracleInput .empty (inputContext leftWidth rightWidth) Reference) :
    (algorithm leftWidth rightWidth).run.RestoresBorrowed environment input := by
  apply AlgorithmRun.restoresBorrowed_of_circuit
  intro reference history _ state
  exact Circuit.borrowedRestored_of_noBorrowedQuantum
    (code leftWidth rightWidth) environment (by rfl) reference state

/-- The concrete native multiplication run solves the independent arithmetic
and storage contract. -/
@[entrypoint] public theorem main (leftWidth rightWidth : Nat) :
    ∃ candidate, Algorithm.Solves (allowAllocation := true) candidate
  (problem leftWidth rightWidth) := by
  refine ⟨algorithm leftWidth rightWidth, ?_⟩
  constructor
  · intro environment _witness Reference input _valid _initialization
    exact success_probability leftWidth rightWidth environment input
  · intro _environment _witness _Reference _input _valid _initialization _requirement impossible
    cases impossible
  · intro environment _witness Reference input _valid _initialization
    exact restores_borrowed leftWidth rightWidth environment input
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    exact le_of_eq (actual_events leftWidth rightWidth path)
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    exact actual_resident leftWidth rightWidth path
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    exact actual_auxiliary leftWidth rightWidth path
  · intro _environment _witness _Reference _input _valid _initialization _path _supported
    exact le_of_eq (Circuit.quantumTime_classicalModel _ _)
  · change (code leftWidth rightWidth).size ≤ 3
    exact Nat.le_refl 3

end

end QuantumAlg.ClassicalEndpoints.Arithmetic.MulFull
