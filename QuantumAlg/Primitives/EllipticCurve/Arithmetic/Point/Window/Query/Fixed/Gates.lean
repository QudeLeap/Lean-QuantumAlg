/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.GateBounds
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Events
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Resources.Counts

/-! # Every actual shared query path retains the original three native gate bounds -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution Execution.ClassicalWorkspace Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {wordWidth lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wholeBank : parameters.physical.toQuantum.wires = bank.layout.wires)
  (copies : Cells ctx (copyShapes wordWidth)) (copiesDistinct : copies.Distinct)
  (parityRoles : ∀ index, (parameters.parity index).role = .workspace)
  (parityDistinct : Function.Injective (fun index => (parameters.parity index).key))
  (outputDistinct : Function.Injective (fun index => (parameters.output index).key))
  (outputSeparate : ∀ index, (parameters.output index).key ≠ parameters.mask.key)

private def gateCount (focus : AlgorithmGate.Coordinate)
    (code : Circuit (Model (services := services)) ctx ctx false) (path : code.Path) : Nat :=
  ResourcePool.count (model := Model (services := services)) (.gate focus) (code.resourcePool path)

private def unlookupGateLimit (focus : AlgorithmGate.Coordinate) : Nat :=
  (if AlgorithmGate.Coordinate.singleQubit = focus then 2 * wordWidth else 0) +
    ResourcePool.count (model := Model (services := services)) (.gate focus)
      (RuntimeUnlookup.restorationEnvelope services wordWidth lowWidth highRemaining)

private lemma unlookup_gateCount_le (focus : AlgorithmGate.Coordinate)
    (path : (unlookup (services := services) parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate).Path) :
    gateCount focus (unlookup parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate) path ≤ unlookupGateLimit
        (wordWidth := wordWidth) (lowWidth := lowWidth) (highRemaining := highRemaining)
        (services := services) focus := by
  unfold unlookup at path ⊢
  unfold gateCount unlookupGateLimit
  rw [Circuit.resourcePool_count_seq]
  exact Nat.add_le_add
    ((readout parameters outputDistinct outputSeparate).directReset_gate_count_le
      (resultTarget parameters bank wholeBank) _ _ _ _ focus path.1)
    ((ResourcePool.le_iff_count.mp
      (FixedUnlookup.restoration_pool_le _ _ _ _ _ _ _ _ _ path.2))
      (.gate (model := Model (services := services)) focus))

/-- Separate gate ceilings cover the charged fixed load, inserted body and measured restoration. -/
lemma gateCount_le (focus : AlgorithmGate.Coordinate)
    (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (path : (circuit (services := services) parameters bank wholeBank copies copiesDistinct
      parityRoles parityDistinct outputDistinct outputSeparate body).Path) :
    gateCount focus (circuit parameters bank wholeBank copies copiesDistinct
      parityRoles parityDistinct outputDistinct outputSeparate body) path ≤
      FixedLookup.gateLimit (highRemaining + lowWidth) wordWidth focus +
        (ResourcePool.count (model := Model (services := services)) (.gate focus)
            (body.eventCost BitWord.model services) +
          unlookupGateLimit (wordWidth := wordWidth) (lowWidth := lowWidth)
            (highRemaining := highRemaining) (services := services) focus) := by
  let target := parameters.frame.cycleTarget parameters.lookup
    parameters.outsideAddress parameters.outsideStack
  let placed := resultTarget parameters bank wholeBank
  have loading := FixedLookup.code_gateCost_le (oracles := .empty) (services := services)
    parameters.source parameters.lookup target parameters.physical parameters.sameWires placed
    copies copiesDistinct parameters.height focus path.1
  have loadBound := (MaskParallel.gateCost_eq_count (oracles := .empty) (services := services)
    focus (load parameters bank wholeBank copies copiesDistinct) path.1).symm.le.trans loading
  have finished := unlookup_gateCount_le parameters bank wholeBank parityRoles parityDistinct
    outputDistinct outputSeparate focus path.2.2
  unfold circuit at path ⊢
  unfold gateCount
  rw [Circuit.resourcePool_count_seq, Circuit.resourcePool_count_seq]
  have native :
      ResourcePool.count (model := Model (services := services)) (.gate focus)
        ((Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
          (allowAllocation := false) body).resourcePool path.2.1) =
      ResourcePool.count (model := Model (services := services)) (.gate focus)
        (body.eventCost BitWord.model services) :=
    congrArg (ResourcePool.count (model := Model (services := services)) (.gate focus))
      (UnitaryCircuit.ofList_eventTrace_eq_eventCost body BitWord.model services)
  rw [native]
  exact Nat.add_le_add loadBound (Nat.add_le_add le_rfl finished)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
