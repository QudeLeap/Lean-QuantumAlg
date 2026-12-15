/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Targeted
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Targeted.Instrument
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.ExistingBits
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Observation
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Restoration.Readout
import all QuantumAlg.Core.Execution.Instrument.Comparison.History
import all QuantumAlg.Core.Execution.Instrument.Comparison.Measurement

/-! # The scoped loader keeps all original query outcomes and the complete returned Store -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution Execution.ClassicalWorkspace Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {wordWidth lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining)
  (targets : QueryTargets parameters)
  (parityRoles : ∀ index, (parameters.parity index).role = .workspace)
  (parityDistinct : Function.Injective (fun index => (parameters.parity index).key))
  (outputDistinct : Function.Injective (fun index => (parameters.output index).key))
  (outputSeparate : ∀ index, (parameters.output index).key ≠ parameters.mask.key)
  (onto : Function.Surjective encoding.encode)
  (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
  (environment : (Model (services := services)).Environment)

/-- The existing parity slots, complete returned Store and measured operator are identical. -/
private lemma targeted_restore_original (onto : Function.Surjective encoding.encode)
    (store : Store ctx) :
    ((targetedRestoreLaw parameters targets parityRoles parityDistinct environment).record store
      ()).1 =
      (RuntimeUnlookup.restorationRecord (services := services) parameters.frame parameters.physical
        parameters.sameWires (.storage parameters.mask.toCStorageRef) parameters.parity
        parameters.temporary (RuntimeTable.splitInputs parameters.source) store).1 ∧
    (targetedRestoreLaw parameters targets parityRoles parityDistinct environment).operator store
      () =
      (RuntimeUnlookup.restorationOperator (services := services)
        parameters.frame parameters.physical
        parameters.sameWires (.storage parameters.mask.toCStorageRef)
          parameters.parity parameters.temporary
        (RuntimeTable.splitInputs parameters.source) environment.quantum store : HilbertOperator
          ctx.register) := by
  let cells := ExistingBits.cells _ parameters.parity parityRoles
  have matching (index : Fin (2 ^ lowWidth)) :
      (targets.lowWord.layout.wire
        (targets.lowWord.position index)).identity =
        (parameters.physical.toQuantum.wire (parameters.frame.lowWord.bit index).wire).identity :=
    congrArg QuantumWire.identity (targets.low_matches index).symm
  have sameParity : workspaceBit cells = parameters.parity :=
    funext (ExistingBits.workspaceBit_cells _ parameters.parity parityRoles)
  have fixed := FixedUnlookup.fixed_restoration_matches_original (services := services)
    parameters.frame parameters.physical parameters.sameWires targets.lowWord
    cells (ExistingBits.cells_distinct _ parameters.parity parityRoles parityDistinct)
    (.storage parameters.mask.toCStorageRef) parameters.temporary
      (RuntimeTable.splitInputs parameters.source)
    onto matching environment store
  have runtime := FixedUnlookup.runtime_restoration_matches_original (services := services)
    parameters.frame parameters.physical parameters.sameWires cells
    (.storage parameters.mask.toCStorageRef) parameters.temporary
    (RuntimeTable.splitInputs parameters.source) environment.quantum store
  dsimp only at runtime fixed
  rw [sameParity] at runtime
  exact ⟨fixed.1.trans runtime.1.symm, fixed.2.trans (congrArg Subtype.val runtime.2.symm)⟩

/-- The original and scoped query associate the same complete Store and operator to each outcome. -/
lemma targeted_record_operator (store : Store ctx) (outcome : Outcome (services := services)
  parameters) :
    let fixed := targetedInstrument parameters targets parityRoles parityDistinct
      outputDistinct outputSeparate onto body environment
    let original := parameters.instrument body environment
    (fixed.record store outcome).1 = (original.record store outcome).1 ∧
      fixed.operator store outcome = original.operator store outcome := by
  let measured := measuredWordFinalStore (oracles := .empty) (services := services)
    parameters.physical parameters.sameWires parameters.frame.result parameters.output
    parameters.mask store outcome
  have restoration := targeted_restore_original parameters targets parityRoles parityDistinct
    environment onto measured
  constructor
  · exact restoration.1
  · change ((((targetedRestoreLaw
    parameters targets parityRoles parityDistinct environment).operator
      measured ()) * measuredWordLocalKraus parameters.physical parameters.sameWires
        parameters.frame.result parameters.frame.resultDistinct parameters.output parameters.mask
        store outcome environment.quantum) *
          (body.matrix environment.quantum : HilbertOperator ctx.register)) *
          ((parameters.observedLoader store).matrix environment.quantum : HilbertOperator
            ctx.register) =
      parameters.localOperator body store outcome environment.quantum
    rw [restoration.2]
    simp only [CycleParameters.localOperator, measured, mul_assoc]

private def targetedMeasuredPath
    (path : (targetedScopedCircuit (services := services) parameters targets parityRoles
      parityDistinct
      outputDistinct outputSeparate body).Path) : Outcome (services := services) parameters :=
  path.2.2.1.2.1

private def targetedOriginalMeasuredPath (path : (parameters.insertedCircuit (services := services)
  body).Path) :
    Outcome (services := services) parameters :=
  path.2.2.1.2.1

include onto in
/-- Arbitrary incoming reference, history and service state retain the same measured CQ state. -/
lemma targeted_execute_eq (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    let fixed := targetedScopedCircuit (services := services) parameters targets parityRoles
      parityDistinct outputDistinct outputSeparate body
    let original := parameters.insertedCircuit (services := services) body
    ((fixed.execute environment Reference state).mapHistory (fun entry =>
      (entry.1, (entry.2.1, targetedMeasuredPath parameters targets parityRoles parityDistinct
        outputDistinct outputSeparate body entry.2.2)))) =
      ((original.execute environment Reference state).mapHistory (fun entry =>
        (entry.1, (entry.2.1, targetedOriginalMeasuredPath parameters body entry.2.2)))) := by
  let fixedLaw := targetedInstrument parameters targets parityRoles parityDistinct
    outputDistinct outputSeparate onto body environment
  let originalLaw := parameters.instrument body environment
  exact Instrument.execute_measured_eq fixedLaw originalLaw
    (targetedMeasuredPath parameters targets parityRoles parityDistinct outputDistinct
      outputSeparate body)
    (targetedOriginalMeasuredPath parameters body) (fun _ _ => rfl) (fun _ _ => rfl)
    (targeted_record_operator parameters targets parityRoles parityDistinct
      outputDistinct outputSeparate onto body environment)
    Reference state

include onto in
/-- The scoped query can be composed with the original surrounding measured chronology. -/
lemma targeted_sameOutcomes :
    Circuit.SameOutcomes environment
      (targetedMeasuredPath parameters targets parityRoles parityDistinct
        outputDistinct outputSeparate body) (targetedOriginalMeasuredPath parameters body) := by
  intro Reference History _ state
  exact targeted_execute_eq parameters targets parityRoles parityDistinct
    outputDistinct outputSeparate onto body environment Reference state

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
