/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Zero
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Initialized.Observation
import all QuantumAlg.Core.Execution.Basis.Seeded.Processing

/-! # The zero-round endpoint packs an absent factor and keeps the original reference -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityZero

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (n : Nat)

private abbrev bank := Initialized.bank base noQuantum n

private abbrev packOp := NativeFactorScan.packOp (Initialized.cells base noQuantum n)
  (Initialized.result base noQuantum n)

private abbrev pack : Circuit (executionModel n) (bank base noQuantum n) (bank base noQuantum n) :=
  BitWord.instruction (execution := executionModel n) (packOp base noQuantum n)

/-- The real paid pack reads the latch cleared by the original initializer. -/
lemma atGeometry_output_reference {Reference : Register} {History : Type} [Fintype History]
    (environment : (executionModel n).Environment)
    (state : State base Reference ((executionModel n).HiddenState × History))
    (weight : CShape.Value (.option (.unsignedWord (modulusBits n))) → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((atGeometry base noQuantum n).code.execute environment Reference state)
      (fun entry _ => weight ((atGeometry base noQuantum n).output.eval entry.1))
      left right =
      ExecutionState.referenceFiberSum state (fun _ _ => weight .optionNone) left right := by
  let initial := Initialized.ready base noQuantum n
  let bankCtx := bank base noQuantum n
  let idle := Circuit.id (model := executionModel n) (allowAllocation := true) bankCtx
  let final := pack base noQuantum n
  let readResult := fun store : Store bankCtx =>
    weight (store.read (.storage (Initialized.result base noQuantum n).toCStorageRef))
  let afterInitial := initial.execute environment Reference state
  let afterIdle := idle.execute environment Reference afterInitial
  refine (Circuit.referenceFiberSum_execute_seq
    (environment := environment) initial (idle.seq final) state readResult left right).trans ?_
  refine (Circuit.referenceFiberSum_execute_seq
    (environment := environment) idle final afterInitial readResult left right).trans ?_
  have packed :
      ExecutionState.referenceFiberSum (final.execute environment Reference afterIdle)
        (fun entry _ => readResult entry.1) left right =
      ExecutionState.referenceFiberSum afterIdle
        (fun entry _ => weight (NativeFactorScan.latchValue
          (Initialized.cells base noQuantum n) entry.1)) left right := by
    dsimp only [final, pack]
    rw [BitWord.bitWord_instruction_execute, ExecutionState.referenceFiberSum_mapClassical]
    apply congrArg (fun observe => ExecutionState.referenceFiberSum afterIdle observe left right)
    funext entry basis
    exact congrArg weight (NativeFactorScan.pack_result
      (Initialized.cells base noQuantum n) (Initialized.result base noQuantum n) entry.1)
  refine packed.trans ?_
  dsimp only [afterIdle, idle]
  rw [Circuit.execute_id, ExecutionState.referenceFiberSum_mapClassical]
  exact Initialized.ready_latch_reference base noQuantum n (environment := environment)
    state weight left right


/-- The same initialized bank is physically zero in every actual zero-round output block. -/
lemma atGeometry_seeded {Reference : Register} {History : Type} [Fintype History]
    (environment : (executionModel n).Environment)
    (state : State base Reference ((executionModel n).HiddenState × History)) :
    BasisSeeded.Holds (bank base noQuantum n).quantumLayout.zeroLabel
      ((atGeometry base noQuantum n).code.execute environment Reference state) := by
  let initial := Initialized.ready base noQuantum n
  let bankCtx := bank base noQuantum n
  let idle := Circuit.id (model := executionModel n) (allowAllocation := true) bankCtx
  let final := pack base noQuantum n
  let afterInitial := initial.execute environment Reference state
  let afterIdle := idle.execute environment Reference afterInitial
  have initialSeed := Initialized.ready_seeded base noQuantum n (environment := environment) state
  have idleSeed : BasisSeeded.Holds bankCtx.quantumLayout.zeroLabel afterIdle := by
    dsimp only [afterIdle, idle]
    rw [Circuit.execute_id]
    exact BasisSeeded.mapStore _ afterInitial initialSeed id
      (fun entry => (entry.2.1, (entry.2.2, ())))
  refine BasisSeeded.seq (environment := environment) initial (idle.seq final) _ state ?_
  refine BasisSeeded.seq (environment := environment) idle final _ afterInitial ?_
  dsimp only [final, pack]
  rw [BitWord.bitWord_instruction_execute]
  exact BasisSeeded.mapStore _ afterIdle idleSeed
    (fun store => (BitWord.instructionStep (execution := executionModel n)
      (packOp base noQuantum n) store).1)
    (fun entry => (entry.2.1, (entry.2.2, (BitWord.instructionStep (execution := executionModel n)
      (packOp base noQuantum n) entry.1).2)))

/-- The exact width transport preserves the physical zero assertion of the same actual run. -/
lemma run_seeded (width : Nat) (positive : 0 < width) {Reference : Register} {History : Type}
    [Fintype History] (environment : (CapacityQuery.model width).Environment)
    (state : State base Reference ((CapacityQuery.model width).HiddenState × History)) :
    BasisSeeded.Holds (post base noQuantum width).quantumLayout.zeroLabel
      ((run base noQuantum width positive).code.execute environment Reference state) := by
  let n := geometryIndex width
  let atWidth := fun k => AlgorithmRun (CapacityQuery.model k) base
    (post base noQuantum width) (.option (.unsignedWord k))
  let scheduled : atWidth (modulusBits n) := atGeometry base noQuantum n
  have transfer (k : Nat) (same : modulusBits n = k)
      (env : (CapacityQuery.model k).Environment)
      (incoming : State base Reference ((CapacityQuery.model k).HiddenState × History)) :
      BasisSeeded.Holds (post base noQuantum width).quantumLayout.zeroLabel
        ((cast (congrArg atWidth same) scheduled).code.execute env Reference incoming) := by
    subst k
    exact atGeometry_seeded base noQuantum n env incoming
  exact transfer width (geometry_width width) environment state

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityZero
