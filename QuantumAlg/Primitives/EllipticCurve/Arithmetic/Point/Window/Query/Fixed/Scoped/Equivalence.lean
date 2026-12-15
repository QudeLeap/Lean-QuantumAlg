/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Readout.Original.Tail
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Observation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.LocalInstrument
import all QuantumAlg.Core.Execution.Instrument.Comparison.History
import all QuantumAlg.Core.Execution.Instrument.Comparison.Measurement

/-! # The scoped loader keeps all original query outcomes and the complete returned Store -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution Execution.ClassicalWorkspace Gate.ClassicalMask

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
  (onto : Function.Surjective encoding.encode)
  (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
  (environment : (Model (services := services)).Environment)

/-- The original and scoped query associate the same complete Store and operator to each outcome. -/
lemma scoped_record_operator (store : Store ctx) (outcome : Outcome (services := services)
  parameters) :
    let fixed := scopedInstrument parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate onto body environment
    let original := parameters.instrument body environment
    (fixed.record store outcome).1 = (original.record store outcome).1 ∧
      fixed.operator store outcome = original.operator store outcome := by
  let measured := measuredWordFinalStore (oracles := .empty) (services := services)
    parameters.physical parameters.sameWires parameters.frame.result parameters.output
    parameters.mask store outcome
  let cells := ExistingBits.cells _ parameters.parity parityRoles
  have sameParity : workspaceBit cells = parameters.parity :=
    funext (ExistingBits.workspaceBit_cells _ parameters.parity parityRoles)
  have fixed := fixed_restoration_at_readout_matches parameters bank wholeBank parityRoles
    parityDistinct environment onto measured
  have actual := FixedUnlookup.runtime_restoration_matches_original (services := services)
    parameters.frame parameters.physical parameters.sameWires cells
    (.storage parameters.mask.toCStorageRef) parameters.temporary
    (splitInputs parameters.source) environment.quantum measured
  dsimp only at actual
  rw [sameParity] at actual
  refine ⟨fixed.1.trans actual.1.symm, ?_⟩
  have operator := fixed.2.trans (congrArg Subtype.val actual.2.symm)
  exact congrArg (fun matrix => matrix *
    measuredWordLocalKraus parameters.physical parameters.sameWires parameters.frame.result
      parameters.frame.resultDistinct parameters.output parameters.mask store outcome
      environment.quantum * (body.matrix environment.quantum : HilbertOperator ctx.register) *
        ((parameters.observedLoader store).matrix environment.quantum :
          HilbertOperator ctx.register)) operator

private def originalMeasuredPath (path : (parameters.insertedCircuit (services := services)
  body).Path) :
    Outcome (services := services) parameters :=
  path.2.2.1.2.1

include onto in
/-- Arbitrary incoming reference, history and service state retain the same measured CQ state. -/
lemma scoped_execute_eq (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    let fixed := scopedCircuit (services := services) parameters bank wholeBank parityRoles
      parityDistinct outputDistinct outputSeparate body
    let original := parameters.insertedCircuit (services := services) body
    ((fixed.execute environment Reference state).mapHistory (fun entry =>
      (entry.1, (entry.2.1, scopedMeasurementPath parameters bank wholeBank
        parityRoles parityDistinct
        outputDistinct outputSeparate body entry.2.2)))) =
      ((original.execute environment Reference state).mapHistory (fun entry =>
        (entry.1, (entry.2.1, originalMeasuredPath parameters body entry.2.2)))) := by
  let fixedLaw := scopedInstrument parameters bank wholeBank parityRoles parityDistinct
    outputDistinct outputSeparate onto body environment
  let originalLaw := parameters.instrument body environment
  exact Instrument.execute_measured_eq fixedLaw originalLaw
    (scopedMeasurementPath parameters bank wholeBank parityRoles parityDistinct outputDistinct
      outputSeparate body)
    (originalMeasuredPath parameters body) (fun _ _ => rfl) (fun _ _ => rfl)
    (scoped_record_operator parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate onto body environment)
    Reference state

include onto in
/-- The scoped query can be composed with the original surrounding measured chronology. -/
lemma scoped_sameOutcomes :
    Circuit.SameOutcomes environment
      (scopedMeasurementPath parameters bank wholeBank parityRoles parityDistinct
        outputDistinct outputSeparate body) (originalMeasuredPath parameters body) := by
  intro Reference History _ state
  exact scoped_execute_eq parameters bank wholeBank parityRoles parityDistinct
    outputDistinct outputSeparate onto body environment Reference state

include onto in
/-- The selected physical implementation preserves every external label on arbitrary inputs. -/
lemma selected_sameStore :
    Circuit.SameOutcomes environment
      (left := Word.selected parameters bank wholeBank parityRoles parityDistinct outputDistinct
        outputSeparate body) (right := parameters.insertedCircuit body) (fun _ => ())
      (fun _ => ()) := by
  have original := Circuit.SameOutcomes.map environment
    (scoped_sameOutcomes parameters bank wholeBank parityRoles parityDistinct outputDistinct
      outputSeparate onto body environment) (fun _ => ())
  intro reference History _ state
  have projected := Word.selected_projected parameters bank wholeBank parityRoles parityDistinct
    outputDistinct outputSeparate body environment reference state onto
  have marked := congrArg (fun returned : State ctx reference (services.HiddenState × History) =>
    returned.mapHistory (fun entry => (entry.1, (entry.2, ())))) projected
  unfold Circuit.executeForgettingPath at marked
  rw [State.mapHistory_comp, State.mapHistory_comp] at marked
  exact marked.trans (original reference state)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
