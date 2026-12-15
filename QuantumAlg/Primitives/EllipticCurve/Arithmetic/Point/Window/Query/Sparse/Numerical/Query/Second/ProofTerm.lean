/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public meta import Lean.Elab.Term.TermElabM

/-! # Proof term for the original second query read -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-- Name the declarations and local inputs of the original selected second-query read. -/
syntax (name := originalSecondSelectedReadSyntax)
  "originalSecondSelectedRead[" ident,+ "][" ident,+ "]" : term

/-- Elaborate the selected read with its original input width, seed, and stored-word proof. -/
@[term_elab originalSecondSelectedReadSyntax]
public meta def originalSecondSelectedReadTerm : Lean.Elab.Term.TermElab :=
  fun stx _ _ _ => do
    let context ← Lean.getLCtx
    let declarations ← stx[1].getSepArgs.mapM fun identifier => do
      let name ← Lean.realizeGlobalConstNoOverload identifier
      pure name
    let arguments ← stx[3].getSepArgs.mapM fun argument => do
      let name := argument.getId
      let some binding := context.findFromUserName? name |
        throwError "Missing original second query argument {name}"
      pure binding.toExpr
    let #[bodyName, numeratorName, modulusName, seedName, resultName] := declarations |
      throwError "Expected the second query body and its seeded modular read theorem"
    let #[params, capacity, within, stream, highRemaining, lowWidth, bounded, fits, words,
      seedWithin, input, numerator, result, flags, address, fieldModulus, sameModulus, initial,
      coordinates, numeric, stored] := arguments |
      throwError "Expected the original second query read arguments"
    let inputType ← Lean.Meta.inferType input
    unless inputType.isAppOfArity ``Fin 1 do
      throwError "Expected the original finite input word"
    let limit := inputType.getAppArgs[0]!
    let applyNamed := fun name args => Lean.mkAppN (Lean.mkConst name) args
    let modulus := applyNamed modulusName #[params]
    let paid := applyNamed bodyName
      #[params, capacity, within, stream, highRemaining, lowWidth, bounded, fits, words, initial]
    let previous := applyNamed numeratorName #[capacity, .proj ``Prod 0 initial]
    let selected := Lean.Expr.proj ``Fin 0
      (Lean.mkAppN words #[.proj ``Prod 0 coordinates, .proj ``Prod 1 coordinates])
    let seed := applyNamed seedName
      #[modulus, capacity, seedWithin, input, numerator, flags, address]
    pure (applyNamed resultName
      #[limit, paid, previous, numerator, result, selected, modulus, fieldModulus, numeric,
        seed, sameModulus, stored])

/-- Apply a named original second-query declaration to an ordered list of local bindings. -/
syntax (name := originalSecondCallSyntax)
  "originalSecondCall[" ident "][" ident,+ "]" : term

/-- Build the original second-query application from the exact named declaration and arguments. -/
@[term_elab originalSecondCallSyntax]
public meta def originalSecondCallTerm : Lean.Elab.Term.TermElab :=
  fun stx _ _ _ => do
    let declaration ← Lean.realizeGlobalConstNoOverload stx[1]
    let context ← Lean.getLCtx
    let arguments ← stx[3].getSepArgs.mapM fun argument => do
      let name := argument.getId
      let some binding := context.findFromUserName? name |
        throwError "Missing original second query application argument {name}"
      pure binding.toExpr
    pure (Lean.mkAppN (Lean.mkConst declaration) arguments)

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
