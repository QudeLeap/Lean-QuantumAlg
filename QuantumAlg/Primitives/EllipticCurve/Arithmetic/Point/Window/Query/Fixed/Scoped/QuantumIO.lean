/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.QuantumIO
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Resources

/-! # Actual lexical mask-copy scopes have no added measurement or preparation -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

open Execution Execution.ClassicalWorkspace Gate.ClassicalMask

noncomputable section

namespace FixedLookup

private lemma scopedCode_other_count {Data : Type} {encoding : BinaryLabelEncoding Data}
    {addressWidth wordWidth : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (source : CInputRef ctx (.fixedVector (2 ^ (addressWidth + 1)) (.unsignedWord wordWidth)))
    (frame : SelectorFrame encoding addressWidth) (target : LookupTarget frame wordWidth)
    (physical : QubitLayout encoding.width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (placement : OwnedTarget ctx wordWidth) (height : Nat)
    (event : Resource.Event (Model (oracles := .empty) (services := services)))
    (notGate : ∀ coordinate, event ≠ .gate coordinate)
    (notClassical : ∀ coordinate, event ≠ .classicalOperation coordinate)
    (path : (scopedCode (oracles := .empty) (services := services)
      source frame target physical same placement height).Path) :
    ResourcePool.count event
      ((scopedCode source frame target physical same placement height).resourcePool path) = 0 := by
  let weight : Resource.Event (Model (oracles := .empty) (services := services)) → Nat :=
    fun current => if current = event then 1 else 0
  have counted := ResourcePool.weightedCount_eq_count_of_indicator weight event (fun _ => rfl)
  have bounded := withCellsWithQuantumWiresFrom_weightedCount_le
    (model := Model (oracles := .empty) (services := services))
    (transport := Transport.id ctx) (same := rfl) (shapes := copyShapes wordWidth)
    (body := scopedBody source frame target physical same placement height) weight 0
    (fun cells distinct lift _ wires extension selected => by
      unfold scopedBody at selected ⊢
      rw [counted, Circuit.resourcePool_embed]
      exact (code_count_zero_of_nongate_nonclassical (lift.liftInput source) frame target physical
        (same.trans (quantumLayout_wires_of_quantumWires wires))
        (placement.underPrefix extension) cells distinct height event notClassical notGate
          selected).le)
    path
  exact Nat.eq_zero_of_le_zero ((counted _).symm.le.trans bounded)

end FixedLookup

namespace FixedInsertion

open EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {wordWidth lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wholeBank : parameters.physical.toQuantum.wires = bank.layout.wires)
  (parityRoles : ∀ index, (parameters.parity index).role = .workspace)
  (parityDistinct : Function.Injective (fun index => (parameters.parity index).key))
  (outputDistinct : Function.Injective (fun index => (parameters.output index).key))
  (outputSeparate : ∀ index, (parameters.output index).key ≠ parameters.mask.key)
  (event : Resource.Event (Model (services := services)))
  (notGate : ∀ coordinate, event ≠ .gate coordinate)
  (notClassical : ∀ coordinate, event ≠ .classicalOperation coordinate)

include notGate notClassical in
/-- The complete scoped query retains exactly the original Z readouts and no fresh preparation. -/
lemma scoped_nongate_count (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (path : (scopedCircuit (services := services) parameters bank wholeBank parityRoles
      parityDistinct
      outputDistinct outputSeparate body).Path) :
    ResourcePool.count event ((scopedCircuit parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate body).resourcePool path) =
      if (.measurement (2 : ℕ+) : Resource.Event (Model (services := services))) = event then
        wordWidth else 0 := by
  let placed := resultTarget parameters bank wholeBank
  have loading := FixedLookup.scopedCode_other_count parameters.source parameters.lookup
    (parameters.frame.cycleTarget parameters.lookup parameters.outsideAddress
      parameters.outsideStack)
    parameters.physical parameters.sameWires placed parameters.height event notGate notClassical
      path.1
  have native := UnitaryCircuit.unitaryCircuit_event_count_classical_context body BitWord.model
    services event
  have nativeZero : ResourcePool.count event (body.eventCost BitWord.model services) = 0 := by
    rw [native]
    cases event with
    | gate coordinate => exact (notGate coordinate rfl).elim
    | oracle impossible => exact nomatch impossible
    | classicalOperation _ | classicalQuery _ | preparation _ | measurement _ => rfl
  have reset := ResultFrame.directReset_other_count event notGate notClassical
    (readout parameters outputDistinct outputSeparate) placed parameters.physical
    parameters.sameWires parameters.frame.result parameters.frame.resultDistinct path.2.2.1
  have restoring := FixedUnlookup.restoration_count_zero_of_nongate_nonclassical
    event notGate notClassical parameters.frame parameters.physical parameters.sameWires
    (lowTarget parameters bank wholeBank) (ExistingBits.cells _ parameters.parity parityRoles)
    (ExistingBits.cells_distinct _ parameters.parity parityRoles parityDistinct)
    (.storage parameters.mask.toCStorageRef) parameters.temporary
    (RuntimeTable.splitInputs parameters.source) path.2.2.2
  rw [scoped_resourcePool, ResourcePool.count_add, ResourcePool.count_add]
  let resetCode := (readout parameters outputDistinct outputSeparate).directReset
    (oracles := .empty) (services := services) placed parameters.physical parameters.sameWires
    parameters.frame.result parameters.frame.resultDistinct
  let restoreCode := restore (services := services) parameters bank wholeBank parityRoles
    parityDistinct
  have tail := Circuit.resourcePool_count_seq resetCode restoreCode event path.2.2
  exact (congrArg₂ (· + ·) loading (congrArg₂ (· + ·) nativeZero
    (tail.trans (congrArg₂ (· + ·) reset restoring)))).trans (by simp)

end FixedInsertion

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
