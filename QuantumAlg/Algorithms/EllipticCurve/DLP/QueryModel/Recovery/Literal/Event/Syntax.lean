/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Lean.Elab.Term
public meta import Lean.Elab.SyntheticMVars
public meta import Lean.Meta.Tactic.Simp
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Literal.Event.Width
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Complete.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.FiniteWidthAllowance
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Add.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.FiniteWidthAllowances
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Sub.FiniteEnvelope
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.NormalizedRecovery.Native.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Decode.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Exposure.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Negate.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Preparation.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Preparation.Bounds
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Scale
import all QuantumAlg.Components.Classical.FirstAccepted.Resources
import all QuantumAlg.Components.Classical.Modular.Reduce.Native.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Selection.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.EventLedger
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.RawEngine.EventLedger
import all QuantumAlg.Components.Classical.TerminalDecode.Resources
import all QuantumAlg.Components.Classical.Word.PowerOfTwo.Resources
import all QuantumAlg.Components.Classical.Word.Split.Resources

/-! # Literal native events for the original ECDLP resource contract -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Canonical.QueryModel.Recovery

open Execution ClassicalRoutines
open ClassicalRoutines.EllipticCurve ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Native

private lemma originalECDLP_word_coordinate {p : Nat} {E : PrimeFieldShortWeierstrass p}
    (I : ECDLPInstance E) (coordinate : Resource.ClassicalOpLabel) :
    BitWord.selectedCoordinate (execution := Sampling.executionModel I) coordinate = coordinate :=
  rfl

open Lean Elab Term Meta

public meta section

private def eventEnvelopeDefinitions : Array Name := #[
  ``eventWidthAllowance, ``samplingWidthAllowance, ``Scalar.qubits, ``Scalar.roundSingleQubit,
  ``Scalar.roundCnot, ``Scalar.roundMeasurements, ``attemptWidthAllowance,
  ``exposureWidthAllowance, ``preparationWidthAllowance, ``inverseWidthAllowance,
  ``rawInverseWidthAllowance, ``verificationWidthAllowance, ``scalarWidthAllowance,
  ``FirstAccepted.nativeEnvelope, ``FirstAccepted.decisionEvents, ``FirstAccepted.copyEvents]

private def recoveryEventDefinitions : Array Name := #[
  ``measuredDecodeEnvelope, ``measuredPackEvent, ``TerminalDecode.envelope,
  ``TerminalDecode.bitEnvelope, ``TerminalDecode.shiftEvent, ``TerminalDecode.incrementEvent,
  ``Word.Split.splitTrace, ``Word.Split.shiftTrace, ``preparationSeedEvents,
  ``Word.PowerOfTwo.shiftTrace, ``scaleBodyEvents, ``preparationFinalEnvelope, ``negateEvents,
  ``NumberTheory.Checked.Native.checkedDecisionEvents, ``selectedExposureEvents,
  ``exposureCopyEvents, ``FiniteCyclicDLP.NormalizedRecovery.Native.recoveryEvents]

private def arithmeticEventDefinitions : Array Name := #[
  ``ConstantWord.envelope, ``ConstantWord.bitEnvelope, ``ConstantWord.shiftEvent,
  ``ConstantWord.incrementEvent, ``NumberTheory.XGCD.Native.initializationLedger,
  ``NumberTheory.XGCD.Native.activeLedger, ``NumberTheory.XGCD.Native.outputLedger,
  ``NumberTheory.XGCD.Native.nativeEvent,
  ``NumberTheory.Checked.SignedReduction.Native.signedReductionLedger,
  ``EllipticCurve.PointEquality.coreEnvelope, ``EllipticCurve.PointEquality.coreTrace,
  ``EllipticCurve.Add.Native.additionWidthEnvelope, ``EllipticCurve.Add.Native.classifierTrace,
  ``EllipticCurve.Add.Native.caseMaximum, ``EllipticCurve.Add.Native.armWidthAllowance,
  ``EllipticCurve.Add.Native.infinityTrace,
  ``EllipticCurve.Add.Native.affineWidthAllowance, ``EllipticCurve.Add.Native.affineWidthStage,
  ``EllipticCurve.Add.Native.doublingWidthAllowance, ``EllipticCurve.Add.Native.doublingWidthStage,
  ``EllipticCurve.Field.Native.coefficientWidthAllowance,
  ``EllipticCurve.Field.Native.coefficientEngineAllowance,
  ``EllipticCurve.Field.Native.additionWidthAllowance,
  ``EllipticCurve.Field.Native.additionPrefixTrace,
  ``EllipticCurve.Field.Native.multiplicationWidthAllowance,
  ``EllipticCurve.Field.Native.loadedSubtractionEnvelope,
  ``EllipticCurve.Field.Native.loadedSubtractionResize,
  ``EllipticCurve.Field.Native.loadedSubtractionFlags,
  ``EllipticCurve.Field.Native.reductionWidthAllowance, ``Modular.Reduce.Native.reductionEvents]

private def eventRewrites : Array Name := #[
  ``originalECDLP_word_coordinate, ``ResourcePool.ofList_append, ``ResourcePool.ofList_replicate,
  ``ResourcePool.ofList_cons, ``ResourcePool.ofList_nil, ``List.map_cons, ``List.map_nil,
  ``List.nil_append, ``List.cons_append, ``eq_self, ``Bool.false_eq_true, ``ite_true, ``ite_false,
  ``Fin.sum_univ_succ, ``Fin.sum_univ_zero, ``Matrix.cons_val_zero, ``Matrix.cons_val_succ,
  ``add_zero]

private def nativeEventLiteral (source : Expr) (geometry : Array Expr) :
    TermElabM (Expr × Simp.Result) := do
  let original ← mkAppM ``eventWidthAllowance (#[source] ++ geometry)
  let definitions :=
    eventEnvelopeDefinitions ++ recoveryEventDefinitions ++ arithmeticEventDefinitions
  let rules : SimpTheorems ← definitions.foldlM
    (fun rules declaration => rules.addDeclToUnfold declaration) {}
  let rules ← eventRewrites.foldlM (fun rules lemmaName => rules.addConst lemmaName) rules
  let context ← Simp.mkContext (config := {}) (simpTheorems := #[rules])
  let (value, _) ← Meta.simp original context
  return (original, value)

/-- Expand only the independent native allowance on the checked source geometry. -/
elab "declaredECCEvents% " result:ident source:term:max field:term:max sample:term:max
    repeats:term:max : term => do
  let source ← instantiateMVars (← elabTermAndSynthesize source none)
  let geometry ← #[field, sample, repeats].mapM fun value => do
    instantiateMVars (← elabTermAndSynthesize value (some (mkConst ``Nat)))
  let (original, value) ← withoutExporting <| nativeEventLiteral source geometry
  match result.getId with
  | `events => pure value.expr
  | `equality => value.getProof' original
  | _ => throwError "Unknown ECDLP native ledger field"

end

/-- The independent native ledger expands to the checked literal coordinates. -/
lemma eventWidthAllowance_eq_literal {p : Nat} {E : PrimeFieldShortWeierstrass p}
    (I : ECDLPInstance E) (field sample repeats : Nat) :
    eventWidthAllowance I field sample repeats = declaredECCEvents% events I field sample repeats :=
  declaredECCEvents% equality I field sample repeats

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Canonical.QueryModel.Recovery
