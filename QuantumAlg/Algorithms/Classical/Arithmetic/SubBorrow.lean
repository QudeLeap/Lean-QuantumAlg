/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Classical.Arithmetic.SubBorrow.Program
import all QuantumAlg.Algorithms.Classical.Arithmetic.SubBorrow.Program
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
# Fixed-width subtraction with borrow

The endpoint allocates its retained result and executes one native subtraction
instruction on its two actual operands. Its complete output retains both the
borrowed input and the result. Subtraction is the reverse arithmetic relation
of the reversible addition discussed in [VBE95, 9511018.tex:267-282]. The native
classical event budget is independent of that paper's quantum gate costs.
-/

namespace QuantumAlg.ClassicalEndpoints.Arithmetic.SubBorrow

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Independent subtraction-with-borrow specification.

**Input.** Two unsigned `width`-bit words, with no input borrow. All intrinsic
word values are allowed, including width zero and correlated classical inputs.
**Output.** The wrapped difference and outgoing borrow. The complete manifest
retains the borrowed input and the result.
**Resource budget.** One native classical `subBorrow width` event, at most
`3 * width + 1` resident and `width + 1` auxiliary classical bits. The retained
result contributes to auxiliary space. No quantum systems or depth are needed.
**Success.** Exact arithmetic holds with probability one; all borrowed input
correlations with any external reference are restored.
**Source.** Reverse arithmetic in [VBE95, 9511018.tex:267-282]. The native
classical instruction bound does not describe the paper's quantum gate count.
-/
@[expose] public def problem (width : Nat) :
    Problem (.classical BitWord.model .empty) (inputContext width) (outputContext width)
      (outputShape width) where
  Witness := Unit
  valid := fun _ _ _ => True
  initialization := fun _ _ _ => True
  accepts := fun _ _ => accepts width
  successLB := fun _ _ => ⟨1, le_rfl⟩
  states := fun _ _ => []
  resources :=
    { events := ResourcePool.singleton (.classicalOperation (.subBorrow width))
      resident := SpacePool.ofCounts [(.classicalBits, 3 * width + 1)]
      auxiliary := SpacePool.ofCounts [(.classicalBits, width + 1)]
      codeSize := 3 }
  quantumTimeLimit := 0

private def finalStore (width : Nat) (store : Execution.Store (inputContext width)) :
    Execution.Store (outputContext width) :=
  (store.pushRetained ⟨1⟩ (outputShape width) (resultFresh width)).applyOp (subBorrowOp width)

private lemma finalStore_result (width : Nat) (store : Execution.Store (inputContext width)) :
    (finalStore width store).read (resultRead width) =
      CShape.subBorrow width (store.read (inputRef width)) := by
  change ((store.pushRetained ⟨1⟩ (outputShape width) (resultFresh width)).applyOp
    (subBorrowOp width)).read (.storage (subBorrowOp width).outputRef.toCStorageRef) = _
  rw [Execution.Store.read_applyOp_output]
  change CShape.subBorrow width
    ((store.pushRetained ⟨1⟩ (outputShape width) (resultFresh width)).read
      ((inputRef width).underRetained ⟨1⟩ (outputShape width) (resultFresh width))) = _
  rw [Execution.Store.read_pushRetained_underRetained]

private lemma subBorrow_arithmetic (width : Nat) (input : (inputShape width).Value) :
    let output := CShape.subBorrow width input
    input.first.toNat + output.second.toBool.toNat * 2 ^ width =
        input.second.toNat + output.first.toNat ∧
      output.second.toBool = decide (input.first.toNat < input.second.toNat) := by
  cases input with
  | product left right =>
      cases left with
      | unsignedWord left =>
          cases right with
          | unsignedWord right =>
              constructor
              · have reconstruct :=
                  ClassicalAlgorithms.SubBorrow.subBorrow_eval_reconstruct
                    { left := left, right := right }
                rw [ClassicalAlgorithms.SubBorrow.subBorrow_eval_borrow,
                  ClassicalAlgorithms.SubBorrow.subBorrow_eval_low_eq_wrapping]
                  at reconstruct
                exact reconstruct
              · rfl

private lemma finalStore_accepts (width : Nat) (store : Execution.Store (inputContext width)) :
    accepts width store ((finalStore width store).read (resultRead width)) := by
  unfold accepts
  rw [finalStore_result]
  exact subBorrow_arithmetic width (store.read (inputRef width))

private lemma actual_events (width : Nat) (path : (code width).Path) :
    (code width).resourcePool path =
      ResourcePool.singleton (model := .classical BitWord.model .empty) (.classicalOperation
        (.subBorrow width)) := by
  change ResourcePool.ofList (model := .classical BitWord.model .empty) [.classicalOperation
    (.subBorrow width)] = _
  simp

private lemma actual_resident (width : Nat) (path : (code width).Path) :
    (code width).peakResidentSpace path ≤
      (SpacePool.ofCounts [(.classicalBits, 3 * width + 1)] : SpacePool .classical) := by
  intro axis
  cases axis
  change Nat.max (width + width)
    (Nat.max (width + 1 + (width + width))
      (Nat.max (width + 1 + (width + width)) 0)) ≤ 3 * width + 1
  simp only [Nat.max_zero, Nat.max_self]
  exact max_le (by omega) (by omega)

private lemma actual_auxiliary (width : Nat) (path : (code width).Path) :
    (code width).peakAuxiliarySpace path ≤
      (SpacePool.ofCounts [(.classicalBits, width + 1)] : SpacePool .classical) := by
  intro axis
  cases axis
  change Nat.max 0 (Nat.max (width + 1) (Nat.max (width + 1) 0)) ≤ width + 1
  simpa only [Nat.max_zero, Nat.max_self, Nat.zero_max] using Nat.le_refl (width + 1)

private def finalRecord (width : Nat)
    (entry : Execution.Store (inputContext width) × ClassicalOracleModel.empty.HiddenState) :
    (algorithm width).run.Record :=
  let retained := entry.1.pushRetained ⟨1⟩ (outputShape width) (resultFresh width)
  let result := BitWord.instructionStep
    (execution := .classical BitWord.model .empty) (subBorrowOp width) retained
  (result.1, (entry.2, (entry.1, ((), result.2))))

private lemma execution_eq_map (width : Nat)
    (environment : (ExecutionModel.classical BitWord.model .empty).Environment)
    (Reference : Register)
    (state : ExecutionState
      (Execution.Store (inputContext width) × ClassicalOracleModel.empty.HiddenState)
      (Register.prod (inputContext width).register Reference)) :
    (algorithm width).run.execute environment Reference state =
      state.mapClassical (finalRecord width) := by
  simp only [algorithm, AlgorithmRun.execute, code, Circuit.execute_seq,
    Circuit.execute_retain, BitWord.bitWord_instruction_execute,
    Execution.State.mapHistory, ExecutionState.executionState_mapClassical_comp,
    Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

private lemma relational_distribution (width : Nat)
    (environment : (ExecutionModel.classical BitWord.model .empty).Environment)
    {Reference : Register}
    (input : Execution.OracleInput .empty (inputContext width) Reference) :
    (algorithm width).relationalDistribution environment input =
      (input.state.toPMF input.normalized).map
        (fun entry => (entry.1, (finalStore width entry.1).read (resultRead width))) := by
  apply AlgorithmRun.relationalDistribution_eq_map_of_block_mass
    (algorithm width).run environment input (finalRecord width)
  intro record
  rw [execution_eq_map]

private lemma success_probability (width : Nat)
    (environment : (ExecutionModel.classical BitWord.model .empty).Environment)
    {Reference : Register}
    (input : Execution.OracleInput .empty (inputContext width) Reference) :
    (1 : ENNReal) ≤ ((algorithm width).relationalDistribution environment input).toOuterMeasure
      {pair | accepts width pair.1 pair.2} := by
  rw [relational_distribution]
  apply le_of_eq
  symm
  apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
  intro pair supported
  obtain ⟨store, _inputSupported, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
  exact finalStore_accepts width store.1

private lemma restores_borrowed (width : Nat)
    (environment : (ExecutionModel.classical BitWord.model .empty).Environment)
    {Reference : Register}
    (input : Execution.OracleInput .empty (inputContext width) Reference) :
    (algorithm width).run.RestoresBorrowed environment input := by
  apply AlgorithmRun.restoresBorrowed_of_circuit
  intro reference history _ state
  exact Circuit.borrowedRestored_of_noBorrowedQuantum
    (code width) environment (by rfl) reference state

/-- The concrete native subtraction run solves the independent arithmetic and storage contract. -/
@[entrypoint] public theorem main (width : Nat) :
    ∃ candidate, Algorithm.Solves (allowAllocation := true) candidate (problem width) := by
  refine ⟨algorithm width, ?_⟩
  constructor
  · intro environment _witness Reference input _valid _initialization
    exact success_probability width environment input
  · intro _environment _witness _Reference _input _valid _initialization _requirement impossible
    cases impossible
  · intro environment _witness Reference input _valid _initialization
    exact restores_borrowed width environment input
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    exact le_of_eq (actual_events width path)
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    exact actual_resident width path
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    exact actual_auxiliary width path
  · intro _environment _witness _Reference _input _valid _initialization _path _supported
    exact le_of_eq (Circuit.quantumTime_classicalModel _ _)
  · change (code width).size ≤ 3
    exact Nat.le_refl 3

end

end QuantumAlg.ClassicalEndpoints.Arithmetic.SubBorrow
