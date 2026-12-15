/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Lean.Elab.Term
public meta import Lean.Elab.SyntheticMVars
public meta import Lean.Meta.Tactic.Simp
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Table.Basis
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Table.Literal
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Word
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Scalar
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Nearest
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Setup
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Schedule
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Inventory
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Caps

/-! # Literal native event ledger for the common P-256 entrypoint -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger

open Lean Meta Elab Term

public meta section

private def mainLedgerDefinitions : Array Name := #[
  ``scopedLiteralBudget, ``literalQuantumAllowance, ``literalRemainder,
  ``literalOpening, ``literalRetry, ``literalOutput, ``literalLoad]

private def windowLedgerDefinitions : Array Name := #[
  ``literalSchedule, ``fullTableNativeLiteral, ``tailTableNativeLiteral,
  ``literalPoint, ``pointLabels, ``packedMask, ``prepareLabels, ``seedLabels,
  ``parityLiteral, ``literalMask]

private def prefixLedgerDefinitions : Array Name := #[
  ``literalPreparation, ``literalCutoff, ``literalScan, ``literalScanRound,
  ``literalOffset, ``literalSample, ``literalUnpack, ``literalSigned,
  ``literalFamily, ``sumDoubles, ``coefficientLiteral]

private def coefficientLedgerDefinitions : Array Name := #[
  ``rawInitializationLiteral, ``rawStepLiteral, ``rawOutputLiteral,
  ``signedCorrectionLiteral, ``signedMagnitudeLabels, ``signedReductionLabels]

private def fieldLedgerDefinitions : Array Name := #[
  ``literalAdd, ``literalSub, ``literalMul,
  ``literalLoader, ``label]

private def recoveryPreparationDefinitions : Array Name := #[
  ``literalNearestExposure, ``preparationLiteral260, ``decodeLiteral520,
  ``splitLiteral260, ``seedLiteral260, ``scaleLiteral260,
  ``preparationFinalLiteral260]

private def recoveryInverseDefinitions : Array Name := #[
  ``inverseLiteral260, ``rawLiteral260, ``rawInitializationLiteral261,
  ``rawStepLiteral261, ``rawOutputLiteral261, ``signedCorrectionLiteral260,
  ``correctionMagnitudeLabels260, ``correctionReductionLabels260]

private def recoverySelectionDefinitions : Array Name := #[
  ``selectedLiteral260, ``normalizedResultLiteral260, ``copiedResultLiteral260,
  ``literalVerification, ``literalScalar, ``literalEquality]

private def recoveryVerificationDefinitions : Array Name := #[
  ``literalAddition, ``literalClassifier, ``literalPointPack,
  ``literalInfinity, ``literalDoubling, ``literalGeneric,
  ``literalAffine]

private def literalLedgerRules : Lean.Meta.MetaM Lean.Meta.SimpTheorems := do
  let definitions : Array Name :=
    mainLedgerDefinitions ++ windowLedgerDefinitions ++ prefixLedgerDefinitions ++
      coefficientLedgerDefinitions ++
      fieldLedgerDefinitions ++ recoveryPreparationDefinitions ++ recoveryInverseDefinitions ++
      recoverySelectionDefinitions ++ recoveryVerificationDefinitions
  let initial : Lean.Meta.SimpTheorems := {}
  let rules ← definitions.foldlM Lean.Meta.SimpTheorems.addDeclToUnfold initial
  let listTheorems : Array Lean.Name := #[``List.cons_append, ``List.nil_append]
  listTheorems.foldlM (fun rules theoremName => Lean.Meta.SimpTheorems.addConst rules theoremName)
    rules

private def literalLedgerContext (rules : Lean.Meta.SimpTheorems) :
    Lean.Meta.MetaM Lean.Meta.Simp.Context :=
  let theorems : Lean.Meta.SimpTheoremsArray := Array.singleton rules
  Lean.Meta.Simp.mkContext (simpTheorems := theorems)

/-- Expand only the fixed independent ledger, preserving multiplicities and coordinate maxima. -/
elab "literalP256Events% " field:ident : term => withoutExporting do
  let expression : Lean.Expr := Lean.mkConst ``scopedLiteralBudget
  let rules ← literalLedgerRules
  let context ← literalLedgerContext rules
  let (result, _) ← Lean.Meta.simp expression context
  match field.getId with
  | `events => pure result.expr
  | `equality => Lean.Meta.Simp.Result.getProof' expression result
  | _ => throwError "Unknown P-256 event ledger field"

end

/-- The entrypoint uses the certified native ledger at every coordinate. -/
lemma scopedLiteralBudget_eq :
    scopedLiteralBudget = literalP256Events% events := literalP256Events% equality

end QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger
