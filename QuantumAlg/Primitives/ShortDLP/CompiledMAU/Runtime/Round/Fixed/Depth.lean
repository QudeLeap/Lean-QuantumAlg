/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Core.Execution.Measurement.Sequence
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Circuit.Depth
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Reload
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Placement
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed.Space
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Bounds
import all QuantumAlg.Components.Classical.Model.BitWord.Execution

/-! # Unit depth of the original fixed measured tail and a real compiled member -/

namespace QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound.Fixed

noncomputable section

/-- Independent unit depth of readout, packing, full bank reset and seed reload. -/
def measuredSuffixUnitDepthBound (m ell width N : Nat) : Nat :=
  resultBits m ell width +
    (1 + (2 * totalQubits (registerParameters m ell width) + reloadXCount m ell width N))

variable {ctx : RuntimeCtx .quantum} (m ell width : Nat)
  (sameWires : ctx.quantumWires = (runtimeLayout m ell width).wires)

/-- The original ordered measurements, packed result, reset and literal seed reload. -/
def measuredSuffix (N : Nat)
    (cells : Fin (resultBits m ell width) → CWriteRef ctx (.finite 2))
    (result : CWriteRef ctx (.bits (resultBits m ell width))) : Circuit model ctx ctx :=
  .seq (Circuit.measurementSequence (readouts m ell width sameWires cells))
    (.seq (BitWord.instruction (packing m ell width cells result))
      (resetReload m ell width sameWires N))

private lemma fixedResetReload_unitDepth_le (N : Nat)
    (path : (resetReload m ell width sameWires N).Path) :
    (resetReload m ell width sameWires N).depth (fun _ => 1) path ≤
      2 * totalQubits (registerParameters m ell width) + reloadXCount m ell width N := by
  change (ZReset.BankParallel.code
      (RuntimePlacement.shortDLP_runtimePlacement_qubits m ell width sameWires)
      BitWord.model).depth (fun _ => 1) path.1 +
    DepthExpr.depthEval (fun _ => 1)
      ((RuntimePlacement.reloadProgram m ell width sameWires N).eventDepth
        BitWord.model .empty) ≤ _
  apply Nat.add_le_add
  · exact (ZReset.BankParallel.code_unitDepth_le (services := .empty)
      (operations := BitWord.model)
      (RuntimePlacement.shortDLP_runtimePlacement_qubits m ell width sameWires)
      path.1).trans_eq (congrArg (2 * ·) (systemCount m ell width sameWires))
  · change DepthExpr.depthEval (fun _ => 1)
      ((CompiledMAU.reloadProgram m ell width N).eventDepth BitWord.model .empty) ≤ _
    exact (UnitaryCircuit.unitaryCircuit_unit_depth_classical_context
      (CompiledMAU.reloadProgram m ell width N) BitWord.model .empty).le.trans
      (shortDLP_reload_unitDepth m ell width N).le

/-- Every path of the same actual measured suffix pays all original fixed instructions. -/
lemma measuredSuffix_unitDepth_le (N : Nat)
    (cells : Fin (resultBits m ell width) → CWriteRef ctx (.finite 2))
    (result : CWriteRef ctx (.bits (resultBits m ell width)))
    (path : (measuredSuffix m ell width sameWires N cells result).Path) :
    (measuredSuffix m ell width sameWires N cells result).depth (fun _ => 1) path ≤
      measuredSuffixUnitDepthBound m ell width N := by
  have measured :=
    (Circuit.measurementSequence_unitDepth (allowAllocation := true) (gates := AlgorithmGate.model)
      (oracles := .empty) (operations := BitWord.model) (classicalOracles := .empty)
      (readouts m ell width sameWires cells) path.1).trans
      (shortDLP_runtimeReadouts_length m ell width sameWires cells)
  exact Nat.add_le_add measured.le
    (Nat.add_le_add (Nat.le_refl 1)
      (fixedResetReload_unitDepth_le m ell width sameWires N path.2.2))

/-- The same measured suffix composes with every path of the actual supplied member. -/
lemma memberWithMeasuredSuffix_unitDepth_le (N : Nat)
    (member : Circuit model ctx ctx)
    (memberBound : ∀ path : member.Path,
      member.depth (fun _ => 1) path ≤ compiledCircuitEventUnitDepth m ell width N)
    (cells : Fin (resultBits m ell width) → CWriteRef ctx (.finite 2))
    (result : CWriteRef ctx (.bits (resultBits m ell width)))
    (path : (member.seq (measuredSuffix m ell width sameWires N cells result)).Path) :
    (member.seq (measuredSuffix m ell width sameWires N cells result)).depth
      (fun _ => 1) path ≤
        compiledCircuitEventUnitDepth m ell width N + measuredSuffixUnitDepthBound m ell width N :=
  Nat.add_le_add (memberBound path.1)
    (measuredSuffix_unitDepth_le m ell width sameWires N cells result path.2)

/-- The original compiled member at any fixed chosen pair of units. -/
def fixedMember (N : Nat) (generator target : (ZMod N)ˣ) : Circuit model ctx ctx :=
  .unitary (RuntimePlacement.memberProgram m ell width sameWires N generator target)

/-- Every path of that actual compiled member followed by the fixed suffix obeys the old budget. -/
lemma fixedMemberWithMeasuredSuffix_unitDepth_le (N : Nat) (generator target : (ZMod N)ˣ)
    (cells : Fin (resultBits m ell width) → CWriteRef ctx (.finite 2))
    (result : CWriteRef ctx (.bits (resultBits m ell width)))
    (path : ((fixedMember m ell width sameWires N generator target).seq
      (measuredSuffix m ell width sameWires N cells result)).Path) :
    ((fixedMember m ell width sameWires N generator target).seq
      (measuredSuffix m ell width sameWires N cells result)).depth (fun _ => 1) path ≤
        compiledCircuitEventUnitDepth m ell width N +
          measuredSuffixUnitDepthBound m ell width N := by
  refine memberWithMeasuredSuffix_unitDepth_le m ell width sameWires N
    (fixedMember m ell width sameWires N generator target) ?_ cells result path
  intro _
  change DepthExpr.depthEval (fun _ => 1)
    ((compiledCircuit m ell width N generator target).eventDepth BitWord.model .empty) ≤ _
  exact compiledCircuit_eventUnitDepth_classical_context_le m ell width N generator target
    BitWord.model .empty

end

end QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound.Fixed
