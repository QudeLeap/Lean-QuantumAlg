/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Lean.Elab.Term
public meta import Lean.Elab.SyntheticMVars
public meta import Lean.Meta.Tactic.Simp
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Events.Counts
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Literal.PhysicalEvents
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Literal.StaticSize
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Literal.WordWork
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.WordSupport
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Geometry
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Floor.Operations
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Pool.Checks
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.WordSupport
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.OperationSupport
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Operations
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Alphabet
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Controller
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Integer
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Components.Classical.TerminalDecode.Resources
import all QuantumAlg.Components.Classical.FirstAccepted.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.Trivial.Native.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.NormalizedRecovery.Native.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Decode.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Preparation.Bounds
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Preparation.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Negate.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Scale
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Exposure.Resources
import all QuantumAlg.Components.Classical.Modular.Reduce.Native.Resources
import all QuantumAlg.Components.Classical.Word.Split.Resources
import all QuantumAlg.Components.Classical.Word.PowerOfTwo.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Selection.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Model
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Bounds
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Correction.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Classification
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Magnitude
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Finalization
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.RawEngine.Resources
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.RawEngine
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.Initialization
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.ActiveStep
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Coefficient.Step
import all QuantumAlg.Util.Classical.NumberTheory.Extended.ExactWidth
import all QuantumAlg.Util.Classical.NumberTheory.Euclidean

/-! # Elaborate the binary solver's proved budgets as checked literal arithmetic -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalRoutines RetryController
open ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Native
open ClassicalRoutines.NumberTheory.Checked.SignedReduction
open ClassicalRoutines.NumberTheory.Checked.SignedReduction.Native

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]

private def paidEventFormula (source : KnownOrderProblem G) :
    ResourcePool ((Geometry.ofProblem source).model G) :=
  literalPhysicalEventBudget source + declaredWordBudget (Geometry.ofProblem source) G

private lemma paid_event_formula_eq (source : KnownOrderProblem G) :
    paidEventFormula source = completeEventBudget source :=
  congrArg (· + declaredWordBudget (Geometry.ofProblem source) G)
    (literal_physical_events_eq source)

private def staticSizeAtSource (source : KnownOrderProblem G) : Nat :=
  staticSizeFormula (groupWidth source) (OrderPreparation.width source) (Fintype.card G)

private lemma selected_word_coordinate (geometry : Geometry) (label : Resource.ClassicalOpLabel) :
    BitWord.selectedCoordinate (execution := geometry.model G) label = label := rfl

end

open Lean Meta Elab Term

public meta section

private def allowanceDefinitions : Array Name := #[
  ``paidEventFormula, ``literalPhysicalEventBudget, ``declaredWordBudget,
  ``wordAllowanceAlphabet, ``wordRecoveryAllowance, ``wordWorkFormula]

private def alphabetDefinitions : Array Name := #[
  ``guardAlphabet, ``trivialAlphabet, ``calibrationAlphabet, ``selectionAlphabet,
  ``preparationAlphabet, ``preparationLabels, ``slotComparisonEnvelope,
  ``FiniteCyclicDLP.Trivial.Native.zeroEvents, ``controllerAlphabet,
  ``RetryController.wordEvent]

private def constantWordDefinitions : Array Name := #[
  ``ConstantWord.envelope, ``ConstantWord.bitEnvelope, ``ConstantWord.shiftEvent,
  ``ConstantWord.incrementEvent, ``operationPool, ``powerBits, ``countBits]

private def slotControllerDefinitions : Array Name := #[
  ``baseBits, ``retryCapacity, ``capacity, ``FirstAccepted.nativeEnvelope,
  ``FirstAccepted.decisionEvents, ``FirstAccepted.copyEvents]

private def recoveryEnvelopeDefinitions : Array Name := #[
  ``floorOperationEnvelope, ``floorPreparationEnvelope, ``floorExposureEnvelope,
  ``resizeOrderCharge, ``measuredDecodeEnvelope, ``measuredPackEvent,
  ``TerminalDecode.envelope, ``TerminalDecode.bitEnvelope, ``TerminalDecode.shiftEvent]

private def recoveryTraceDefinitions : Array Name := #[
  ``TerminalDecode.incrementEvent, ``Word.Split.splitTrace, ``Word.Split.shiftTrace,
  ``preparationSeedEvents, ``Word.PowerOfTwo.shiftTrace, ``scaleBodyEvents,
  ``preparationFinalEnvelope, ``negateEvents, ``selectedExposureEvents, ``exposureCopyEvents,
  ``FiniteCyclicDLP.NormalizedRecovery.Native.recoveryEvents]

private def inverseDefinitions : Array Name := #[
  ``NumberTheory.Checked.Native.Shared.checkedInverseEnvelope,
  ``NumberTheory.Checked.Native.checkedSelectionEnvelope,
  ``NumberTheory.Checked.Native.checkedDecisionEvents,
  ``NumberTheory.XGCD.Native.rawEnvelope, ``NumberTheory.XGCD.Native.initializationEvents,
  ``NumberTheory.XGCD.Native.activeEvents, ``NumberTheory.XGCD.Native.rawOutputEvents,
  ``NumberTheory.XGCD.coefficientUpdateEvents,
  ``ClassicalAlgorithms.NumberTheory.Euclid.gcdFuel]

private def reductionDefinitions : Array Name := #[
  ``signedReductionEnvelope, ``signedWidth, ``xgcdWidth, ``signClassificationEvents,
  ``signedMagnitudeEvents, ``finalCorrectionEvents, ``negativeCorrectionEvents,
  ``Modular.Reduce.Native.reductionEvents]

private def ledgerDefinitions : Array (Array Name) := #[
  allowanceDefinitions, alphabetDefinitions, constantWordDefinitions, slotControllerDefinitions,
  recoveryEnvelopeDefinitions, recoveryTraceDefinitions, inverseDefinitions, reductionDefinitions]

private def ledgerRewrites : Array Name := #[
  ``ResourcePool.ofList_append, ``ResourcePool.ofList_replicate,
  ``ResourcePool.ofList_cons, ``ResourcePool.ofList_nil,
  ``List.map_cons, ``List.map_nil, ``List.nil_append, ``List.cons_append,
  ``eq_self, ``Bool.false_eq_true, ``ite_true, ``ite_false,
  ``selected_word_coordinate, ``ClassicalAlgorithms.NumberTheory.XGCD.executionCoefficientWidth_eq]

private def expandWordLedger (source : Expr) : MetaM (Expr × Expr) := do
  let expression ← mkAppM ``paidEventFormula #[source]
  let thms : SimpTheorems ← ledgerDefinitions.foldlM
    (fun (state : SimpTheorems) (names : Array Name) =>
      names.foldlM (fun (inner : SimpTheorems) (name : Name) =>
        inner.addDeclToUnfold name) state) {}
  let thms : SimpTheorems ← ledgerRewrites.foldlM
    (fun (state : SimpTheorems) (name : Name) => state.addConst name) thms
  let context ← Simp.mkContext (config := {}) (simpTheorems := #[thms])
  let (result, _) ← Meta.simp expression context
  let original ← mkAppM ``paid_event_formula_eq #[source]
  let proof ← mkEqTrans (← mkEqSymm original) (← result.getProof' expression)
  return (result.expr, proof)

/-- Insert the literal native event formula and emit a kernel-checked equality on demand. -/
elab "dlpEventField% " kind:ident source:term:max : term => withoutExporting do
  let source ← instantiateMVars (← elabTermAndSynthesize source none)
  let (literal, proof) ← expandWordLedger source
  match kind.getId with
  | `events => pure literal
  | `equality => pure proof
  | _ => throwError "Unknown binary solver event field"

/-- Insert the explicit arithmetic formula for the independent stored syntax bound. -/
elab "dlpStaticSize% " source:term:max : term => withoutExporting do
  let source ← instantiateMVars (← elabTermAndSynthesize source none)
  let expression ← mkAppM ``staticSizeAtSource #[source]
  let some expanded ← unfoldDefinition? expression (ignoreTransparency := true)
    | throwError "Missing the binary solver's static size formula"
  let some literal ← unfoldDefinition? expanded (ignoreTransparency := true)
    | throwError "Missing the binary solver's arithmetic size formula"
  return literal

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
