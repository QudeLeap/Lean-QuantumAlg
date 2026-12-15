/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Lean

/-! # Owners of shared arithmetic recovery expressions -/

open Lean

public meta section
namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

private def namesLiteralRecoveryShared : Array String := #[
  "literalRecoveryPoolFor", "literalRecoverySetup", "literalRecoveryInit", "literalEarlyFactor",
  "literalRecoveryOutput", "literalPairReset", "literalLoadConstants", "literalRecoveryScan",
  "literalInitialized", "literalNearestTail", "literalSavedTarget", "literalGuardedRecovery"]

private def namesLiteralLllPrefix : Array String := #[
  "literalDecode", "literalPowerWord", "literalBasis", "literalScalePreimage",
  "literalCenteredCoordinate", "literalWideTarget"]

private def namesLiteralLllTail : Array String := #[
  "literalSignedAlphabet"]

private def namesLiteralQuadraticPool : Array String := #[
  "literalNatSub", "literalNatSqrt", "literalQuadraticCandidate", "literalQuadraticCheck"]

private def namesLiteralScanTail : Array String := #[
  "literalPower", "literalMergedExponent", "literalCandidateSelection", "literalFixedSlot",
  "exponentSign", "exponentMagnitude", "exponentTail"]

private def namesLiteralScanPool : Array String := #[
  "fixedPrefixEvents", "literalScaleEvents"]

private def endpointOwnerScope : Name :=
  .str `QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands
    "Endpoint"

private def budgetOwnerScope : Name :=
  .str endpointOwnerScope "Literal"

/-- Exact recovery definitions unfolded by RSA and the declared EH checker input. -/
public def recoveryLiteralOwners : Array (Name × Array String) := #[
  (.str (.str budgetOwnerScope "Recovery") "Shared", namesLiteralRecoveryShared),
  (.str (.str budgetOwnerScope "Lll") "Prefix", namesLiteralLllPrefix),
  (.str (.str budgetOwnerScope "Lll") "Tail", namesLiteralLllTail),
  (.str budgetOwnerScope "QuadraticPool", namesLiteralQuadraticPool),
  (.str (.str budgetOwnerScope "Scan") "Tail", namesLiteralScanTail),
  (.str (.str budgetOwnerScope "Scan") "Pool", namesLiteralScanPool)]

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
end
