/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Lean.Elab.Term
public import QuantumAlg.Util.Entrypoint.Metadata
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.ScalarBudget
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Size
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Space.Literal
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.EndpointPool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Recovery
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Scan.Tail
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Scan.Pool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Lll.Prefix
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Lll.Tail
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.DrawPool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.QuadraticPool

/-!
# Elaborate the typed EH event literal

The emitted term is the complete literal event budget. The notation expands
only this budget's already-typed arithmetic helpers. The ordinary entrypoint
validator still inspects the resulting expression and every native coordinate.
-/

open Lean Elab Term Meta

public meta section
namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

private def namesLiteralEndpointPool : Array String := #[
  "literalEndpointEvents", "literalRoundEnvelope", "literalMember", "literalMemberSetup",
  "literalMemberCopy", "literalReset", "literalSelectAndPack", "literalDraw"]

private def namesLiteralDrawPool : Array String := #[
  "literalProposal", "literalDecision"]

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

private def namesLiteralScalarBudget : Array String := #[
  "literalEhSpace", "literalEhSize", "literalEhTime"]

private def namesLiteralSize : Array String := #[
  "completedSyntax", "observationSyntax", "recoverySyntax"]

private def namesLiteral : Array String := #[
  "allocationWidth", "classicalSyntax"]

private def endpointOwnerScope : Name :=
  .str `QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands
    "Endpoint"

private def budgetOwnerScope : Name :=
  .str endpointOwnerScope "Literal"

private def literalHelpers : Array (Name × Array String) := #[
  (.str budgetOwnerScope "EndpointPool", namesLiteralEndpointPool),
  (.str budgetOwnerScope "DrawPool", namesLiteralDrawPool),
  (.str budgetOwnerScope "Recovery", #["literalRecoveryPool"]),
  (.str (.str budgetOwnerScope "Recovery") "Shared", namesLiteralRecoveryShared),
  (.str (.str budgetOwnerScope "Lll") "Prefix", namesLiteralLllPrefix),
  (.str (.str budgetOwnerScope "Lll") "Tail", namesLiteralLllTail),
  (.str budgetOwnerScope "QuadraticPool", namesLiteralQuadraticPool),
  (.str (.str budgetOwnerScope "Scan") "Tail", namesLiteralScanTail),
  (.str (.str budgetOwnerScope "Scan") "Pool", namesLiteralScanPool),
  (.str budgetOwnerScope "ScalarBudget", namesLiteralScalarBudget),
  (.str budgetOwnerScope "Size", namesLiteralSize),
  (.str (.str endpointOwnerScope "Space") "Literal", namesLiteral)]

private def isLiteralHelper (name : Name) : CoreM Bool := do
  let .str _ suffix := name | return false
  let env ← getEnv
  return literalHelpers.any fun (owner, declarations) =>
    declarations.contains suffix && Entrypoint.definingOwner env name == owner

private def boolLiteral? (expression : Expr) : Option Bool :=
  if expression.isConstOf ``Bool.true then some true
  else if expression.isConstOf ``Bool.false then some false else none

private def chooseClosedBoolean? (expression : Expr) : MetaM (Option Expr) := do
  unless expression.isAppOfArity ``ite 5 do return none
  let arguments := expression.getAppArgs
  let condition ← withReducible <| whnf arguments[1]!
  unless condition.isAppOfArity ``Eq 3 do return none
  let equality := condition.getAppArgs
  unless equality[0]!.isConstOf ``Bool do return none
  let some left := boolLiteral? equality[1]! | return none
  let some right := boolLiteral? equality[2]! | return none
  return some (if left == right then arguments[3]! else arguments[4]!)

private partial def appendLiteral (left right : Expr) : MetaM Expr := do
  if left.isAppOfArity ``List.nil 1 then return right
  unless left.isAppOfArity ``List.cons 3 do
    throwError "EH literal budget has a nonliteral event list"
  let arguments := left.getAppArgs
  let joined ← appendLiteral arguments[2]! right
  return mkAppN left.getAppFn #[arguments[0]!, arguments[1]!, joined]

private partial def literalPool (expression : Expr) : MetaM Expr := do
  let expression := expression.consumeMData.headBeta
  if let .letE _ _ value body _ := expression then
    return ← literalPool (body.instantiate1 value)
  if let .const name _ := expression.getAppFn then
    if ← isLiteralHelper name then
      let some reduced ← unfoldDefinition? expression (ignoreTransparency := true)
        | throwError "EH literal budget cannot expand {name}"
      return ← literalPool reduced
  if let some chosen ← chooseClosedBoolean? expression then
    return ← literalPool chosen
  if expression.isAppOfArity ``List.append 3 then
    let arguments := expression.getAppArgs
    let left ← literalPool arguments[1]!
    let right ← literalPool arguments[2]!
    return ← appendLiteral left right
  if expression.isAppOfArity ``HAppend.hAppend 6 then
    let arguments := expression.getAppArgs
    if arguments[0]!.isAppOf ``List && arguments[1]!.isAppOf ``List &&
        arguments[2]!.isAppOf ``List then
      let left ← literalPool arguments[4]!
      let right ← literalPool arguments[5]!
      return ← appendLiteral left right
  if expression.isApp then
    return mkAppN expression.getAppFn (← expression.getAppArgs.mapM literalPool)
  return expression

private def eventFieldName : Name := ``literalEndpointEvents

private def spaceFieldName : Name := ``literalEhSpace

private def staticFieldName : Name := ``literalEhSize

private def timeFieldName : Name := ``literalEhTime

/-- Insert one of the already proved literal fields into the checked public resource record. -/
elab "literalEhField% " field:ident modulus:term:max count:term:max : term => do
  let modulus ← instantiateMVars (← elabTerm modulus (some (mkConst ``Nat)))
  let count ← instantiateMVars (← elabTerm count (some (mkConst ``Nat)))
  let leaf (name : Name) := mkApp2 (mkConst name) modulus count
  let value ← match field.getId with
    | `events => pure (leaf eventFieldName)
    | `resident => pure (mkApp (leaf spaceFieldName) (mkConst ``Bool.true))
    | `auxiliary => pure (mkApp (leaf spaceFieldName) (mkConst ``Bool.false))
    | `codeSize => pure (leaf staticFieldName)
    | `time => pure (leaf timeFieldName)
    | _ => throwError "Unknown EH literal resource field"
  withoutExporting do
    literalPool value

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
end
