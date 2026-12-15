/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Stage.Accounting

import all QuantumAlg.Primitives.ShortDLP.Oracle.Stage.Duration

/-!
# Native events and duration through the actual original-width stage

The original placed Hadamard and inverse Fourier words retain their native
coordinates and dependency schedules. Each path pays its added classical
setup and exactly one original oracle event.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

/-- Original native stage allowance plus the paid classical operand preparation. -/
def stageEventBudget (N : Nat) : ResourcePool (model N) :=
  ((canonicalPrep N).eventCost BitWord.model .empty +
    (setupEventBudget N + ResourcePool.singleton (model := model N) (.oracle .groupOperation))) +
    (canonicalReadout N).eventCost BitWord.model .empty

/-- The new paid classical addition is placed before the one original query. -/
def stageDuration (N : Nat) (duration : Resource.Event (model N) → Nat) : Nat :=
  (ShortDLP.DeclaredStage.preparationDuration (Native.parameters N)
    (duration (.gate .singleQubit)) +
      (setupDuration N duration + duration (.oracle .groupOperation))) +
    ShortDLP.DeclaredStage.readoutDuration (Native.parameters N)
      (duration (.gate .singleQubit)) (duration (.gate .cnot))

variable {ctx : RuntimeCtx .quantum} {N : Nat}
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef ctx (ParameterShape N))

private lemma paidStage_accounted (cells : StoredTarget.Cells ctx N)
    (duration : Resource.Event (model N) → Nat)
    (path : (paidStage wires modulus parameter cells).Path) :
    (paidStage wires modulus parameter cells).resourcePool path ≤ stageEventBudget N ∧
      (paidStage wires modulus parameter cells).depth duration path ≤ stageDuration N duration := by
  rcases path with ⟨⟨_, prepared, called⟩, _⟩
  let setup := StoredTarget.setupForOracle (paidOracle N) modulus parameter cells
  have setupPool := paidSetup_resourcePool_le modulus parameter cells prepared
  have setupTime := paidSetup_depth_le modulus parameter cells duration prepared
  have queryEvent := invoke_eventTrace wires (actualGenerator cells) (actualTarget cells) called
  constructor
  · change ResourcePool.ofList
      (((preparationWord wires).eventTrace BitWord.model .empty ++
        (setup.eventTrace prepared ++
          (invoke wires (actualGenerator cells) (actualTarget cells)).eventTrace called)) ++
        (readoutWord wires).eventTrace BitWord.model .empty) ≤ _
    rw [queryEvent, ResourcePool.ofList_append, ResourcePool.ofList_append,
      ResourcePool.ofList_append]
    rw [preparationWord, readoutWord, unitaryOfEqualWires_trace, unitaryOfEqualWires_trace]
    simp only [UnitaryCircuit.ofList_eventTrace_eq_eventCost]
    exact add_le_add (add_le_add le_rfl (add_le_add setupPool le_rfl)) le_rfl
  · change
      (DepthExpr.depthEval duration ((preparationWord wires).eventDepth BitWord.model .empty) +
        (setup.depth duration prepared + duration (.oracle .groupOperation))) +
        DepthExpr.depthEval duration ((readoutWord wires).eventDepth BitWord.model .empty) ≤ _
    rw [preparationWord, readoutWord, unitaryOfEqualWires_depth, unitaryOfEqualWires_depth,
      ShortDLP.DeclaredStage.prepare_duration, ShortDLP.DeclaredStage.readout_duration]
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.add_le_add_right setupTime _) _) _

/-- Actual lexical allocation keeps the same independent stage events and dependencies. -/
lemma scopedStage_accounted (duration : Resource.Event (model N) → Nat)
    (path : (scopedStage wires modulus parameter).Path) :
    (scopedStage wires modulus parameter).resourcePool path ≤ stageEventBudget N ∧
      (scopedStage wires modulus parameter).depth duration path ≤ stageDuration N duration := by
  let law := fun {inner : RuntimeCtx .quantum} (_ : ClassicalWorkspace.Transport ctx inner)
    (_ : ctx.quantumWires = inner.quantumWires) (code : Circuit (model N) inner inner) =>
      ∀ actual : code.Path, code.resourcePool actual ≤ stageEventBudget N ∧
        code.depth duration actual ≤ stageDuration N duration
  have exactUsage := ClassicalWorkspace.withCellsWithQuantumWiresFrom_property (model := model N)
    (ClassicalWorkspace.Transport.id ctx) rfl (operandShapes N)
    (fun cells _ lift _ same _ => scopedBody wires modulus parameter cells lift same)
    law (fun _ _ _ _ _ _ innerUsage => innerUsage)
    (fun cells _ lift _ same _ =>
      paidStage_accounted (wires.trans
        (ClassicalWorkspace.quantumLayout_wires_of_quantumWires same))
        (lift.liftInput modulus) (lift.liftInput parameter) (targetCells cells) duration)
  exact exactUsage path

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
