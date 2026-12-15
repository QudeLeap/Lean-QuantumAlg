/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Lean.Elab.Term
public import QuantumAlg.Util.Entrypoint.Metadata

/-!
# Expansion of already typed resource expressions

Only named definitions in the exact supplied owner set are unfolded. The
ordinary entrypoint checker subsequently inspects every emitted field.
-/

open Lean Elab Term Meta

public meta section
namespace QuantumAlg.Entrypoint

private def isLiteralHelper (owners : Array (Name × Array String)) (name : Name) : CoreM Bool := do
  let .str _ suffix := name | return false
  let env ← getEnv
  return owners.any fun (owner, declarations) =>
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
    throwError "Literal resource expression has a nonliteral event list"
  let arguments := left.getAppArgs
  let joined ← appendLiteral arguments[2]! right
  return mkAppN left.getAppFn #[arguments[0]!, arguments[1]!, joined]

/-- Expand only the explicitly registered helpers owned by the calling literal printer. -/
public partial def expandLiteralFields (owners : Array (Name × Array String))
    (expression : Expr) : MetaM Expr := do
  let expression := expression.consumeMData.headBeta
  if let .letE _ _ value body _ := expression then
    return ← expandLiteralFields owners (body.instantiate1 value)
  if let .const name _ := expression.getAppFn then
    if ← isLiteralHelper owners name then
      let some reduced ← unfoldDefinition? expression (ignoreTransparency := true)
        | throwError "Literal resource expression cannot expand {name}"
      return ← expandLiteralFields owners reduced
  if let some chosen ← chooseClosedBoolean? expression then
    return ← expandLiteralFields owners chosen
  if expression.isAppOfArity `QuantumAlg.BitWord.selectedCoordinate 3 &&
      Entrypoint.definingOwner (← getEnv) `QuantumAlg.BitWord.selectedCoordinate ==
        `QuantumAlg.Components.Classical.Model.BitWord.Selection then
    let label := expression.getAppArgs[2]!
    if ← withTransparency .default <| isDefEq expression label then
      return ← expandLiteralFields owners label
  if expression.isAppOfArity ``List.append 3 then
    let arguments := expression.getAppArgs
    let left ← expandLiteralFields owners arguments[1]!
    let right ← expandLiteralFields owners arguments[2]!
    return ← appendLiteral left right
  if expression.isAppOfArity ``HAppend.hAppend 6 then
    let arguments := expression.getAppArgs
    if arguments[0]!.isAppOf ``List && arguments[1]!.isAppOf ``List &&
        arguments[2]!.isAppOf ``List then
      let left ← expandLiteralFields owners arguments[4]!
      let right ← expandLiteralFields owners arguments[5]!
      return ← appendLiteral left right
  if expression.isApp then
    return mkAppN expression.getAppFn (← expression.getAppArgs.mapM (expandLiteralFields owners))
  return expression

end QuantumAlg.Entrypoint
end
