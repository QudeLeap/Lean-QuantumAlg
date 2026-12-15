/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Classical.Arithmetic.AddCarry.Program
import all QuantumAlg.Algorithms.Classical.Arithmetic.AddCarry.Program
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
# Fixed-width addition with carry

The classical endpoint allocates its result and executes one native addition
instruction. Its complete output retains both the borrowed input and the
result. The arithmetic relation agrees with the low-word and carry
decomposition in [VBE95, 9511018.tex:237-264, 591-618]; its native classical
event is not a count of that paper's quantum gates.
-/

namespace QuantumAlg.ClassicalEndpoints.Arithmetic.AddCarry

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Independent addition-with-carry specification.

**Input.** Two unsigned `width`-bit integers, with no input carry; all intrinsic
word values are allowed, including width zero and correlated classical inputs.
**Output.** Their low `width` sum bits and the outgoing carry. The complete
manifest retains the borrowed input and the result.
**Resource budget.** One native classical `addCarry width` event, at most
`3 * width + 1` resident classical bits and `width + 1` auxiliary classical
bits. The retained result contributes to auxiliary space. The circuit has three
stored nodes and uses no quantum systems or quantum time.
**Success.** The exact arithmetic relation holds with probability one, and the
borrowed input retains all joint correlations with any external reference.
**Source.** The sum/carry decomposition is [VBE95, 9511018.tex:237-264, 591-618].
The budget here is for the native classical instruction, not the paper's
quantum gate implementation.
-/
@[expose] public def problem (width : Nat) :
    Problem (.classical BitWord.model .empty)
      (inputContext width) (outputContext width) (outputShape width) where
  Witness := Unit
  valid := fun _ _ _ => True
  initialization := fun _ _ _ => True
  accepts := fun _ _ => accepts width
  successLB := fun _ _ => ⟨1, le_rfl⟩
  states := fun _ _ => []
  resources :=
    { events := ResourcePool.singleton (.classicalOperation (.addCarry width))
      resident := SpacePool.ofCounts [(.classicalBits, 3 * width + 1)]
      auxiliary := SpacePool.ofCounts [(.classicalBits, width + 1)]
      codeSize := 3 }
  quantumTimeLimit := 0

private def finalStore (width : Nat) (store : Execution.Store (inputContext width)) :
    Execution.Store (outputContext width) :=
  (store.pushRetained ⟨1⟩ (outputShape width) (resultFresh width)).applyOp (additionOp width)

private lemma finalStore_result (width : Nat) (store : Execution.Store (inputContext width)) :
    (finalStore width store).read (resultRead width) =
      CShape.addCarry width (store.read (inputRef width)) := by
  change ((store.pushRetained ⟨1⟩ (outputShape width) (resultFresh width)).applyOp
    (additionOp width)).read (.storage (additionOp width).outputRef.toCStorageRef) = _
  rw [Execution.Store.read_applyOp_output]
  change CShape.addCarry width
    ((store.pushRetained ⟨1⟩ (outputShape width) (resultFresh width)).read
      ((inputRef width).underRetained ⟨1⟩ (outputShape width) (resultFresh width))) = _
  rw [Execution.Store.read_pushRetained_underRetained]

private lemma addCarry_arithmetic (width : Nat) (input : (inputShape width).Value) :
    let output := CShape.addCarry width input
    output.first.toNat + output.second.toBool.toNat * 2 ^ width =
        input.first.toNat + input.second.toNat ∧
      output.second.toBool =
        decide (2 ^ width ≤ input.first.toNat + input.second.toNat) := by
  cases input with
  | product left right =>
      cases left with
      | unsignedWord left =>
          cases right with
          | unsignedWord right =>
              exact ClassicalAlgorithms.AddCarry.addCarry_eval_accepts
                { left := left, right := right }

private lemma finalStore_accepts (width : Nat) (store : Execution.Store (inputContext width)) :
    accepts width store ((finalStore width store).read (resultRead width)) := by
  unfold accepts
  rw [finalStore_result]
  exact addCarry_arithmetic width (store.read (inputRef width))

private lemma actual_events (width : Nat) (path : (code width).Path) :
    (code width).resourcePool path =
      ResourcePool.singleton (model := .classical BitWord.model .empty)
        (.classicalOperation (.addCarry width)) := by
  change ResourcePool.ofList (model := .classical BitWord.model .empty)
    [.classicalOperation (.addCarry width)] = _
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
    (execution := .classical BitWord.model .empty) (additionOp width) retained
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

/-- The concrete native addition run solves the independent arithmetic and storage contract. -/
@[entrypoint]
public theorem main (width : Nat) :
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

end QuantumAlg.ClassicalEndpoints.Arithmetic.AddCarry
