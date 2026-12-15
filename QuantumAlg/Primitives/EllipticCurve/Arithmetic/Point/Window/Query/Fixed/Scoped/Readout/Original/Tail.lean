/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Readout.UnlookupHeadReadout
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Restoration.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Instrument
import all QuantumAlg.Core.Execution.Instrument.Basic

/-! # The complete paid tail on the original physical measured outcome -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {wordWidth lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wholeBank : parameters.physical.toQuantum.wires = bank.layout.wires)
  (parityRoles : ∀ index, (parameters.parity index).role = .workspace)
  (parityDistinct : Function.Injective (fun index => (parameters.parity index).key))
  (outputDistinct : Function.Injective (fun index => (parameters.output index).key))
  (outputSeparate : ∀ index, (parameters.output index).key ≠ parameters.mask.key)
  (environment : (Model (services := services)).Environment)

private def originalRestorationAtReadout (packed : Store ctx) :
    Store ctx × UnitaryOperator ctx.register :=
  FixedUnlookup.originalRestorationAction (services := services) parameters.frame
    parameters.physical parameters.sameWires (ExistingBits.cells _ parameters.parity parityRoles)
    (.storage parameters.mask.toCStorageRef) parameters.temporary
    (RuntimeTable.splitInputs parameters.source) environment.quantum packed

private def fixedRestorationAtReadout :=
  FixedUnlookup.instrument parameters.frame parameters.physical parameters.sameWires
    (lowTarget parameters bank wholeBank) (ExistingBits.cells _ parameters.parity parityRoles)
    (ExistingBits.cells_distinct _ parameters.parity parityRoles parityDistinct)
    (.storage parameters.mask.toCStorageRef) parameters.temporary
    (RuntimeTable.splitInputs parameters.source) environment

private lemma fixed_restoration_at_readout_matches (onto : Function.Surjective encoding.encode)
    (packed : Store ctx) :
    let fixed := fixedRestorationAtReadout parameters bank wholeBank parityRoles parityDistinct
      environment
    let original := originalRestorationAtReadout parameters parityRoles environment packed
    (fixed.record packed ()).1 = original.1 ∧
    fixed.operator packed () = (original.2 : HilbertOperator ctx.register) := by
  let placed := lowTarget parameters bank wholeBank
  have matching (index : Fin (2 ^ lowWidth)) :
      (placed.layout.wire (placed.position index)).identity =
        (parameters.physical.toQuantum.wire (parameters.frame.lowWord.bit index).wire).identity :=
    congrArg QuantumWire.identity ((bank.wordTarget_sameTargets parameters.physical wholeBank
      parameters.frame.lowWord parameters.frame.low.targetDistinct index).symm)
  exact FixedUnlookup.fixed_restoration_matches_original parameters.frame parameters.physical
    parameters.sameWires placed (ExistingBits.cells _ parameters.parity parityRoles)
    (ExistingBits.cells_distinct _ parameters.parity parityRoles parityDistinct)
    (.storage parameters.mask.toCStorageRef) parameters.temporary
    (RuntimeTable.splitInputs parameters.source) onto matching environment packed

/-- The measured reset and paid restoration give the original per-outcome Store and Kraus. -/
lemma unlookup_matches_original_readout (onto : Function.Surjective encoding.encode)
    (Reference : Register) (store : Store ctx)
    (outcome : Outcome (services := services) parameters) :
    let fixed := unlookupLaw parameters bank wholeBank parityRoles parityDistinct outputDistinct
      outputSeparate environment
    let packed := measuredWordFinalStore (oracles := .empty) (services := services)
      parameters.physical parameters.sameWires parameters.frame.result parameters.output
      parameters.mask store outcome
    let original := originalRestorationAtReadout parameters parityRoles environment packed
    (fixed.record store (outcome, ())).1 = original.1 ∧
    Instrument.referenceLift Reference (fixed.operator store (outcome, ())) =
      Instrument.referenceLift Reference (original.2 : HilbertOperator ctx.register) *
      measuredWordKraus (oracles := .empty) (services := services) parameters.physical
        parameters.sameWires parameters.frame.result parameters.frame.resultDistinct
        parameters.output parameters.mask store outcome environment.quantum Reference := by
  let reset := fixedUnlookupReadoutHead parameters bank wholeBank outputDistinct outputSeparate
    environment
  let restore := fixedRestorationAtReadout parameters bank wholeBank parityRoles parityDistinct
    environment
  let packed := measuredWordFinalStore (oracles := .empty) (services := services)
    parameters.physical parameters.sameWires parameters.frame.result parameters.output
    parameters.mask store outcome
  let afterReset := (reset.record store outcome).1
  have starts : afterReset = packed := fixed_unlookup_readout_store parameters bank wholeBank
    outputDistinct outputSeparate environment store outcome
  have restored := fixed_restoration_at_readout_matches parameters bank wholeBank parityRoles
    parityDistinct environment onto packed
  have resetKraus := fixed_unlookup_readout_kraus parameters bank wholeBank outputDistinct
    outputSeparate environment store outcome Reference
  have restoreKraus := (congrArg (fun entry => restore.operator entry ()) starts).trans restored.2
  refine ⟨(congrArg (fun entry => (restore.record entry ()).1) starts).trans restored.1, ?_⟩
  exact (Execution.referenceLift_mul (restore.operator afterReset ())
    (reset.operator store outcome)).trans
    (congrArg₂ (· * ·) (congrArg (Instrument.referenceLift Reference) restoreKraus) resetKraus)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
