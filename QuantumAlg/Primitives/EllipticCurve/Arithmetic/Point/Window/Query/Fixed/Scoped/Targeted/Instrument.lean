/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Targeted
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Instrument
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Exact
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.ExistingBits
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.LocalInstrument
import all QuantumAlg.Core.Execution.Instrument.Recorded

/-! # Actual store and measured instrument of a query at the original Window targets -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution ClassicalWorkspace Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {width low high : Nat} {services : ClassicalOracleModel}
  (parameters : RuntimeTable.CycleParameters encoding ctx width low high)
  (targets : QueryTargets parameters)
  (parityRoles : ∀ index, (parameters.parity index).role = .workspace)
  (parityDistinct : Function.Injective (fun index => (parameters.parity index).key))
  (outputDistinct : Function.Injective (fun index => (parameters.output index).key))
  (outputSeparate : ∀ index, (parameters.output index).key ≠ parameters.mask.key)

private def targetedLoadLaw (onto : Function.Surjective encoding.encode)
    (environment : (Model (services := services)).Environment) :
    Instrument (targetedLoad parameters targets) Unit environment := by
  let selection := parameters.frame.cycleTarget parameters.lookup parameters.outsideAddress
    parameters.outsideStack
  let placed := targets.result
  have matching (index : Fin width) :
      (placed.layout.wire (placed.position index)).identity =
        (parameters.physical.toQuantum.wire (selection.word.bit index).wire).identity :=
    congrArg QuantumWire.identity (targets.result_matches index).symm
  have actual := FixedLookup.scopedCode_execute (services := services) onto parameters.source
    parameters.lookup selection parameters.physical parameters.sameWires placed parameters.height
    parameters.covered matching environment
  exact Instrument.ofUnitaryRecord (targetedLoad parameters targets) environment
    (fun store => (store, Classical.choose actual store))
    (fun store => (parameters.observedLoader store).matrix environment.quantum)
    (Classical.choose_spec actual)

private def targetedRestoreLaw (environment : (Model (services := services)).Environment) :
    Instrument (targetedRestore parameters targets parityRoles parityDistinct) Unit environment :=
  FixedUnlookup.instrument parameters.frame parameters.physical parameters.sameWires
    targets.lowWord (ExistingBits.cells _ parameters.parity parityRoles)
    (ExistingBits.cells_distinct _ parameters.parity parityRoles parityDistinct)
    (.storage parameters.mask.toCStorageRef) parameters.temporary
    (RuntimeTable.splitInputs parameters.source) environment

private def targetedUnlookupLaw (environment : (Model (services := services)).Environment) :
    Instrument
      ((targetedReadout parameters targets outputDistinct outputSeparate).seq
        (targetedRestore parameters targets parityRoles parityDistinct))
      (Outcome (services := services) parameters × Unit) environment :=
  let reset := (readout parameters outputDistinct outputSeparate).instrument targets.result
    parameters.physical parameters.sameWires parameters.frame.result parameters.frame.resultDistinct
    targets.result_matches environment
  reset.seq (targetedRestoreLaw parameters targets parityRoles parityDistinct environment)

private def targetedInstrument (onto : Function.Surjective encoding.encode)
    (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (environment : (Model (services := services)).Environment) :
    Instrument (targetedScopedCircuit parameters targets parityRoles parityDistinct outputDistinct
      outputSeparate body) (Outcome (services := services) parameters) environment :=
  let loaded := targetedLoadLaw parameters targets onto environment
  let native := Instrument.ofUnitaryRecord (Circuit.unitary (allowAllocation := false) body)
    environment (fun store => (store, MaskPair.unitPath body))
    (fun _ => body.matrix environment.quantum)
    (MaskPair.unitary_execute environment body)
  let restored := targetedUnlookupLaw parameters targets parityRoles parityDistinct outputDistinct
    outputSeparate environment
  (loaded.seq (native.embedIdentity.seq restored.embedIdentity)).onOutcomes withUnitOutcomes

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
