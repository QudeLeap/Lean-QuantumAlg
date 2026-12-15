/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.Basic

/-! # Compose two checked equalities of the original point column -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

/-- Compose two checked equalities of the original scheduled point column. -/
syntax (name := originalPointColumnTransSyntax)
  "compose_original_point_column " ident "," ident "," ident : tactic

private meta partial def pointColumnTypeHead (term : Lean.Expr) : Lean.Expr :=
  match term.headBeta.consumeMData with
  | .letE _ _ value rest _ => pointColumnTypeHead (rest.instantiate1 value)
  | head => head

/-- Elaborate composition of the named original point-column equalities with Eq.trans. -/
@[tactic originalPointColumnTransSyntax]
public meta def originalPointColumnTransTactic : Lean.Elab.Tactic.Tactic :=
  fun stx => Lean.Elab.Tactic.withMainContext do
    let proposition ← Lean.realizeGlobalConstNoOverload stx[1]
    let goal ← Lean.Elab.Tactic.getMainGoal
    unless (← goal.getType).consumeMData.getAppFn.isConstOf proposition do
      Lean.throwError "Expected the original scheduled point-column proposition"
    let context ← Lean.getLCtx
    let proofs ← #[3, 5].mapM fun index => do
      let binder := stx[index].getId
      let some binding := context.findFromUserName? binder |
        Lean.throwError "Missing original point-column equality {binder}"
      pure binding.toExpr
    let #[first, second] := proofs |
      Lean.throwError "Expected the two original point-column equalities"
    let before := pointColumnTypeHead (← Lean.instantiateMVars (← Lean.Meta.inferType first))
    let after := pointColumnTypeHead (← Lean.instantiateMVars (← Lean.Meta.inferType second))
    unless before.isAppOfArity ``Eq 3 && after.isAppOfArity ``Eq 3 do
      let headName := fun term : Lean.Expr =>
        match term.getAppFn with
        | .const name _ => toString name
        | .fvar id => toString id.name
        | _ => "non-constant"
      Lean.throwError "Expected two equality types, got {headName before} and {headName after}"
    let .const _ levels := before.getAppFn |
      Lean.throwError "Expected the point-column equality universe"
    let #[carrier, start, middle] := before.getAppArgs |
      Lean.throwError "Expected three operands of the initial point-column equality"
    let finish := after.getAppArgs[2]!
    -- The kernel checks the original common middle and unchanged target when closing the proof.
    goal.assign (Lean.mkAppN (Lean.mkConst ``Eq.trans levels)
      #[carrier, start, middle, finish, first, second])
    Lean.Elab.Tactic.replaceMainGoal []

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
