/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

public import QuantumAlg.Util.Entrypoint.Census

/-!
# Entrypoint attributes and leaf-module enforcement

Import this Lean-only bootstrap through the universal Problem dependency, so a
leaf import loads the attributes and end-of-module check. The linter checks for missing markers
by default and validates explicit markers immediately.
-/

open Lean Meta Elab Command

public meta section
namespace QuantumAlg.Entrypoint

/-- A family or precision binder-role clause in an entrypoint marker. -/
declare_syntax_cat entrypointRole
/-- A named role followed by its literal list of telescope binder names. -/
syntax ident ":=" "[" ident,* "]" : entrypointRole
/-- Mark and validate an executable or approved mathematical-family entrypoint. -/
syntax (name := entrypoint) "entrypoint" (ppSpace entrypointRole)* : attr
/-- Mark one approved conditional result with its explicit explanatory reason. -/
syntax (name := entrypointExempt) "entrypoint_exempt" ppSpace str : attr

/-- Parse role syntax without granting an endpoint permission to extend policy. -/
def parseRoles (stx : Syntax) : AttrM (Bool × Array Name × Array Name) := do
  match stx with
  | `(attr| entrypoint $roles:entrypointRole*) =>
      let mut familyRoles : Option (Array Name) := none
      let mut precisionRoles : Option (Array Name) := none
      for role in roles do
        match role with
        | `(entrypointRole| $roleName:ident := [$names:ident,*]) =>
            if roleName.getId == `family then
              if familyRoles.isSome then throwError "ENTRYPOINT_ROLE: repeated family clause"
              familyRoles := some (names.getElems.map (·.getId))
            else if roleName.getId == `precision then
              if precisionRoles.isSome then throwError "ENTRYPOINT_ROLE: repeated precision clause"
              precisionRoles := some (names.getElems.map (·.getId))
            else
              throwError "ENTRYPOINT_ROLE: unsupported role clause {roleName.getId}"
        | _ => throwError "ENTRYPOINT_ROLE: unsupported role clause"
      return (familyRoles.isSome, familyRoles.getD #[], precisionRoles.getD #[])
  | _ => throwError "ENTRYPOINT_ROLE: malformed entrypoint attribute"

initialize registerBuiltinAttribute {
  name := `entrypoint
  descr := "validate one ordinary executable or approved mathematical circuit-family entrypoint"
  applicationTime := .afterTypeChecking
  add := fun declaration stx kind => do
    unless kind == .global do
      throwError "ENTRYPOINT_ATTRIBUTE: marker must be global"
    discard <| requireLocalPublicTheorem declaration
    rejectDuplicateMarker declaration
    let (isFamily, familyRoles, precisionRoles) ← parseRoles stx
    let record ← withoutExporting
      (validateOrdinary declaration isFamily familyRoles precisionRoles).run'
    modifyEnv (entryRecords.addEntry · record) }

initialize registerBuiltinAttribute {
  name := `entrypointExempt
  descr := "record one of the five approved conditional executable-shaped results"
  applicationTime := .afterTypeChecking
  add := fun declaration stx kind => do
    unless kind == .global do
      throwError "ENTRYPOINT_ATTRIBUTE: exemption marker must be global"
    discard <| requireLocalPublicTheorem declaration
    rejectDuplicateMarker declaration
    let `(attr| entrypoint_exempt $reason:str) := stx
      | throwError "ENTRYPOINT_EXEMPT: expected a string reason"
    let record ← withoutExporting (validateExempt declaration reason.getString).run'
    modifyEnv (entryRecords.addEntry · record) }

/-- Local lint and the independent compiled census cover different omission paths. -/
initialize addLinter {
  name := `quantumalgEntrypointSurface
  run := fun stx => do
    if stx.isOfKind ``Parser.Command.eoi then
      let env ← getEnv
      let records := entryRecords.getState env
      liftTermElabM do
        checkOwnerSurface env.mainModule records
        if quantumalg.entrypoint.enforce.get (← getOptions) then
          checkPublicCensus #[env.mainModule] records }

end QuantumAlg.Entrypoint
end
