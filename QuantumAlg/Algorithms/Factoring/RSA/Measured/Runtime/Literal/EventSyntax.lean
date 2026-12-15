/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Lean.Elab.Term
public import QuantumAlg.Util.Entrypoint.Literal.Syntax
public meta import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Recovery.LiteralOwners
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Events
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Size
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Space.Arithmetic
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Time

/-! # Elaborate independent scalar and native event expressions in the two RSA owners -/

open Lean Elab Term Meta

public meta section
namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

private def literalScope : Name :=
  .str `QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime "Literal"

private def fixedScope : Name :=
  `QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime

private def gateBudgetNames : Array String := #[
  "literalPositiveQuantumBudget", "quantumCoordinates", "namedCoordinates", "singleQubitCount",
  "toffoliEvent", "cnotEvent", "singleQubitEvent", "measurementEvent", "preparationEvent",
  "quantumLedger", "fixedCoordinates"]

private def openingNames : Array String := #[
  "literalDrawEnvelope", "literalSourceProposal", "literalSourceDecision", "literalSetupEnvelope",
  "literalRuntimePower", "literalMultiply", "literalPreparationClassical",
  "literalSelectionClassical", "literalClassicalEvent",
  "literalDecisionInitialization", "literalGcd", "literalDecisionResult", "literalDecisionAccepted"]

private def memberNames : Array String := #[
  "literalMemberClassical", "literalSuffix", "literalPrepared", "literalRow",
  "literalNegativePrefix", "literalInversePreparation"]

private def recoveryOwner : Name :=
  `QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch

private def recoverySizeOwner : Name :=
  .str (.str (.str (.str recoveryOwner "Program") "Runtime") "Size") "Arithmetic"

private def recoverySpaceOwner : Name :=
  .str (.str recoveryOwner "Workspace") "Arithmetic"

private abbrev OwnerFields := Array (Name × Array String)

private def eventOwners : OwnerFields := #[
  (.str literalScope "Events", #["literalRunClassical", "literalRunEvents"]),
  (.str literalScope "Opening", openingNames),
  (.str literalScope "Member", memberNames),
  (.str literalScope "Inverse", #["literalCheckedInverse"])]

private def inverseOwners : OwnerFields := #[
  (`QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.EventLedger,
    #["sharedCheckedOpening", "sharedCheckedResize", "sharedCheckedRaw",
      "sharedCheckedDecision", "sharedCheckedInverseLedger"]),
  (`QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.RawEngine.EventLedger,
    #["initializationLedger", "activeLedger", "outputLedger", "nativeEvent"]),
  (`QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.EventLedger,
    #["signedReductionLedger"])]

private def scalarOwners : OwnerFields := #[
  (.str literalScope "Size",
    #["literalSyntaxBudget", "memberSyntax", "suffixSyntax", "stageSyntax",
      "literalBatchSize", "literalPositiveSize"]),
  (.str literalScope "Time", #["literalQuantumTime", "literalStreamTime"]),
  (.str (.str literalScope "Space") "Arithmetic",
    #["literalCanonicalSpace", "literalAddedArithmetic", "literalQubitArithmetic",
      "literalLiveArithmetic", "literalScratchArithmetic"])]

private def fixedOwners : OwnerFields := #[
  (.str fixedScope "GateBudget", gateBudgetNames),
  (.str (.str fixedScope "Space") "Scratch", #["scalarScratch"]),
  (.str (.str fixedScope "Space") "Round", #["roundScratchBits"]),
  (recoverySizeOwner, #["recoverySizeArithmetic"]),
  (recoverySpaceOwner, #["literalAllocationBits"])]

private def fieldOwners : OwnerFields :=
  Array.append (Array.append eventOwners inverseOwners)
    (Array.append scalarOwners (Array.append fixedOwners recoveryLiteralOwners))

private def scalarField (name : Name) (modulus members rounds : Expr) : Expr :=
  mkApp3 (mkConst name) modulus members rounds

/-- Emit the typed literal fields of the real-target RSA entry. -/
elab "literalRsaField% " field:ident modulus:term:max members:term:max rounds:term:max : term => do
  let modulus ← instantiateMVars (← elabTerm modulus (some (mkConst ``Nat)))
  let members ← instantiateMVars (← elabTerm members (some (mkConst ``Nat)))
  let rounds ← instantiateMVars (← elabTerm rounds (some (mkConst ``Nat)))
  let build name := scalarField name modulus members rounds
  let value ← match field.getId with
    | `events => pure (build ``literalRunEvents)
    | `resident => pure (mkApp (build ``literalCanonicalSpace) (mkConst ``Bool.true))
    | `auxiliary => pure (mkApp (build ``literalCanonicalSpace) (mkConst ``Bool.false))
    | `codeSize => pure (build ``literalSyntaxBudget)
    | `time => pure (build ``literalQuantumTime)
    | _ => throwError "Unknown RSA resource field"
  withoutExporting do
    Entrypoint.expandLiteralFields fieldOwners value

/-- Emit the exact classical event expression independently of the fixed quantum counts. -/
elab "literalRsaClassical% " modulus:term:max members:term:max rounds:term:max : term => do
  let modulus ← instantiateMVars (← elabTerm modulus (some (mkConst ``Nat)))
  let members ← instantiateMVars (← elabTerm members (some (mkConst ``Nat)))
  let rounds ← instantiateMVars (← elabTerm rounds (some (mkConst ``Nat)))
  withoutExporting do
    Entrypoint.expandLiteralFields fieldOwners
      (scalarField ``literalRunClassical modulus members rounds)

end QuantumAlg.Factoring.RSA.Measured.Runtime
end
