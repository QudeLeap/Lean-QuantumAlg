/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Lean.Elab.Term.TermElabM
meta import Lean.Elab.Term

/-! # Embed a typed arithmetic equality side in an entrypoint budget -/

namespace QuantumAlg.Entrypoint

open Lean Elab Term

/-- Instantiate one arithmetic side before the surrounding Problem is elaborated. -/
private meta def literalNatSide (identity : Syntax) (left : Bool)
    (input : Syntax) : TermElabM Expr := do
  let name ← realizeGlobalConstNoOverloadWithInfo identity
  let .forallE _ domain body _ := (← getConstInfo name).type
    | throwError "expected a numeric equality with one input"
  unless domain.isConstOf ``Nat do
    throwError "the numeric equality must have a Nat input"
  let value ← elabTermEnsuringType input (some domain)
  let equality := body.instantiate1 value
  unless equality.isAppOfArity ``Eq 3 && equality.getAppArgs[0]!.isConstOf ``Nat do
    throwError "expected a Nat equality"
  return equality.getAppArgs[if left then 1 else 2]!

/-- The resulting expression is the literal left side, subject to the ordinary budget grammar. -/
elab "literalNatLeft% " identity:ident "," input:term:max : term =>
  literalNatSide identity true input

/-- The resulting expression is the literal right side, subject to the ordinary budget grammar. -/
elab "literalNatRight% " identity:ident "," input:term:max : term =>
  literalNatSide identity false input

end QuantumAlg.Entrypoint
