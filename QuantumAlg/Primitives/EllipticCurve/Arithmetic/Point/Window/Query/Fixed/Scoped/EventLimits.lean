/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Resources.Events
import all QuantumAlg.Components.GateModel.Algorithm.Resources.Hybrid
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.NonGate.Envelope
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Events
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Accounting.Events

/-! # Per-label non-gate allowance on the same actual fixed query -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution Execution.ClassicalWorkspace Gate.ClassicalMask
open QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {wordWidth lowWidth highRemaining : Nat}
  (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wholeBank : parameters.physical.toQuantum.wires = bank.layout.wires)
  (parityRoles : ∀ index, (parameters.parity index).role = .workspace)
  (parityDistinct : Function.Injective (fun index => (parameters.parity index).key))
  (outputDistinct : Function.Injective (fun index => (parameters.output index).key))
  (outputSeparate : ∀ index, (parameters.output index).key ≠ parameters.mask.key)
  (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)

private abbrev ClosedModel := Model (services := .empty)

/-- The measured reset and parity restoration pay their original literal labels. -/
def unlookupEventBudget (wordWidth lowWidth highRemaining : Nat) : ResourcePool ClosedModel :=
  measuredResetWordEnvelope .empty wordWidth +
    RuntimeUnlookup.restorationEnvelope .empty wordWidth lowWidth highRemaining

/-- The finite label inventory before the fixed loader or restoration sees a path. -/
def queryEventBudget (wordWidth lowWidth highRemaining : Nat) : ResourcePool ClosedModel :=
  FixedLookup.scopedCopyEnvelope (highRemaining + lowWidth) wordWidth +
    unlookupEventBudget wordWidth lowWidth highRemaining

private lemma unlookup_pool_le
    (path : (unlookup (services := .empty) parameters bank wholeBank parityRoles
      parityDistinct outputDistinct outputSeparate).Path) :
    (unlookup parameters bank wholeBank parityRoles parityDistinct outputDistinct
      outputSeparate).resourcePool path ≤ unlookupEventBudget wordWidth lowWidth highRemaining := by
  let reset := (readout parameters outputDistinct outputSeparate).directReset
    (oracles := .empty) (services := .empty) (resultTarget parameters bank wholeBank)
    parameters.physical parameters.sameWires parameters.frame.result parameters.frame.resultDistinct
  let restoreCode :=
    restore (services := .empty) parameters bank wholeBank parityRoles parityDistinct
  let cells := ExistingBits.cells _ parameters.parity parityRoles
  have measured : reset.resourcePool path.1 ≤ measuredResetWordEnvelope .empty wordWidth :=
    (readout parameters outputDistinct outputSeparate).directReset_pool_le
      (services := .empty) (resultTarget parameters bank wholeBank) parameters.physical
      parameters.sameWires parameters.frame.result parameters.frame.resultDistinct path.1
  have restored : restoreCode.resourcePool path.2 ≤
      RuntimeUnlookup.restorationEnvelope .empty wordWidth lowWidth highRemaining :=
    FixedUnlookup.restoration_pool_le (services := .empty) parameters.frame parameters.physical
      parameters.sameWires (lowTarget parameters bank wholeBank) cells
      (ExistingBits.cells_distinct _ parameters.parity parityRoles parityDistinct)
      (.storage parameters.mask.toCStorageRef) parameters.temporary
      (RuntimeTable.splitInputs parameters.source) path.2
  exact ClassicalRoutines.EllipticCurve.WindowTables.Accounting.seq_pool_le reset restoreCode
    _ _ path measured restored

private lemma combineQuery (load native finish copy restore : ResourcePool ClosedModel)
    (loading : AlgorithmGate.nonGateEnvelope load ≤ AlgorithmGate.nonGateEnvelope copy)
    (pureAction : AlgorithmGate.nonGateEnvelope native = 0)
    (restoring : finish ≤ restore) :
    AlgorithmGate.nonGateEnvelope (load + (native + finish)) ≤
      AlgorithmGate.nonGateEnvelope (copy + restore) := by
  simp only [AlgorithmGate.nonGateEnvelope_add, pureAction, zero_add]
  exact add_le_add loading (AlgorithmGate.nonGateEnvelope_mono restoring)

/-- Bound the nongate labels of the very same lexically allocated query. -/
lemma scoped_nonGatePool_le
    (path : (scopedCircuit (services := .empty) parameters bank wholeBank parityRoles
      parityDistinct outputDistinct outputSeparate body).Path) :
    AlgorithmGate.nonGateEnvelope
      ((scopedCircuit parameters bank wholeBank parityRoles parityDistinct outputDistinct
        outputSeparate body).resourcePool path) ≤
      AlgorithmGate.nonGateEnvelope (queryEventBudget wordWidth lowWidth highRemaining) := by
  have loading := FixedLookup.scopedCode_nonGatePool_le parameters.source parameters.lookup
    (parameters.frame.cycleTarget parameters.lookup parameters.outsideAddress
      parameters.outsideStack)
    parameters.physical parameters.sameWires (resultTarget parameters bank wholeBank)
    parameters.height path.1
  have finished := unlookup_pool_le parameters bank wholeBank parityRoles parityDistinct
    outputDistinct outputSeparate path.2.2
  rw [scoped_resourcePool]
  exact combineQuery _ _ _ _ _ loading (AlgorithmGate.nonGateEnvelope_unitary body) finished

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
