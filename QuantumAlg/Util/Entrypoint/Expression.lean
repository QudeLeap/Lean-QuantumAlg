/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

public import QuantumAlg.Util.Entrypoint.Metadata

/-!
# Administrative expression boundaries for contract checking

Budget syntax is inspected before arbitrary delta reduction. Model aliases
use a separate controlled normalization policy in the model checker.
-/

open Lean Meta Elab Command

public meta section
namespace QuantumAlg.Entrypoint

/-- Remove only metadata, local lets and beta redexes. -/
partial def administrativeForm (expression : Expr) : Expr :=
  match expression.consumeMData with
  | .letE _ _ value body _ => administrativeForm (body.instantiate1 value)
  | expression =>
      let reduced := expression.headBeta
      if reduced == expression then expression else administrativeForm reduced

/-- Read a natural literal without running notation instances. -/
def naturalLiteral? : Expr → Option Nat
  | .lit (.natVal value) => some value
  | _ => none

/-- Literal constructors are recognized using actual structure metadata. -/
def literalFields (structureName : Name) (expression : Expr) : MetaM (Array (Name × Expr)) := do
  let env ← getEnv
  let some info := getStructureInfo? env structureName
    | throwError "ENTRYPOINT_SCHEMA: missing structure {structureName}"
  let constructor := getStructureCtor env structureName
  let expression := administrativeForm expression
  let arguments := expression.getAppArgs
  unless expression.getAppFn.isConstOf constructor.name &&
      arguments.size == constructor.numParams + info.fieldNames.size do
    throwError "ENTRYPOINT_LITERAL: expected literal {constructor.name}"
  return info.fieldNames.mapIdx fun index field =>
    (field, arguments[constructor.numParams + index]!)

/-- Missing final fields are errors; static size never defaults to zero. -/
def requireField (fields : Array (Name × Expr)) (name : Name) : MetaM Expr := do
  let some entry := fields.find? (fun entry => entry.1 == name)
    | throwError "ENTRYPOINT_SCHEMA: missing field {name}"
  return entry.2

/-- Direct projections from another Problem identify an inherited record update. -/
partial def rejectProblemProjection (expression : Expr) : MetaM Unit := do
  match expression.consumeMData with
  | .proj structureName _ body =>
      if structureName == problemName then
        throwError "ENTRYPOINT_LITERAL: a Problem record update is not a literal contract"
      rejectProblemProjection body
  | .const declaration _ =>
      if let some projection := (← getEnv).getProjectionFnInfo? declaration then
        if projection.ctorName == problemName.str "mk" then
          throwError "ENTRYPOINT_LITERAL: inherited Problem field {declaration}"
  | .app function argument =>
      rejectProblemProjection function
      rejectProblemProjection argument
  | .forallE _ domain body _ | .lam _ domain body _ =>
      rejectProblemProjection domain
      rejectProblemProjection body
  | .letE _ type value body _ =>
      rejectProblemProjection type
      rejectProblemProjection value
      rejectProblemProjection body
  | _ => pure ()

/-- Check the entire dependent telescope using the same local variables. -/
partial def withSharedBinders {α : Type} (mainType problemType : Expr)
    (visit : Array Expr → Expr → Expr → MetaM α)
    (parameters : Array Expr := #[]) : MetaM α := do
  match mainType.consumeMData, problemType.consumeMData with
  | .forallE name mainDomain mainBody mainKind,
      .forallE _ problemDomain problemBody problemKind =>
      unless mainKind == problemKind do
        throwError "ENTRYPOINT_BINDERS: binder kind differs at {parameters.size}"
      unless ← isDefEq mainDomain problemDomain do
        throwError "ENTRYPOINT_BINDERS: binder type differs at {parameters.size}"
      withLocalDecl name mainKind mainDomain fun parameter =>
        withSharedBinders (mainBody.instantiate1 parameter)
          (problemBody.instantiate1 parameter) visit (parameters.push parameter)
  | .forallE .., _ | _, .forallE .. =>
      throwError "ENTRYPOINT_BINDERS: binder count differs"
  | mainResult, problemResult => visit parameters mainResult problemResult

/-- Result shapes distinguished by marker detection: an algorithm with a `Solves` proof,
a direct `Solves` proposition, another algorithm existential, or an unrelated result. -/
inductive EndpointShape where
  | existential
  | directSolves
  | algorithmExists
  | other
  deriving BEq, Inhabited, Repr

/-- No theorem proof is unfolded when recognizing a scientific result. -/
def endpointShape (result : Expr) : MetaM EndpointShape := do
  let result ← whnfR result
  if result.isAppOf solvesName then return .directSolves
  unless result.isAppOfArity ``Exists 2 do return .other
  let arguments := result.getAppArgs
  unless (← whnfR arguments[0]!).isAppOf algorithmName do return .other
  withLocalDeclD `candidate arguments[0]! fun candidate => do
    let body ← whnfR (mkApp arguments[1]! candidate)
    let fields := body.getAppArgs
    if body.isAppOf solvesName && fields.size ≥ 2 &&
        fields[fields.size - 2]! == candidate then return .existential
    return .algorithmExists

/-- Ordinary results use exactly the shared problem arguments in their declared order. -/
def checkOrdinaryShape (declaration : Name) (parameters : Array Expr)
    (result : Expr) : MetaM Expr := do
  let result ← whnfR result
  unless result.isAppOfArity ``Exists 2 do
    throwError "ENTRYPOINT_FORM: expected exactly one Algorithm existential"
  let arguments := result.getAppArgs
  let domain ← whnfR arguments[0]!
  unless domain.isAppOf algorithmName do
    throwError "ENTRYPOINT_FORM: existential domain is not Algorithm"
  withLocalDeclD `candidate domain fun candidate => do
    let body ← whnfR (mkApp arguments[1]! candidate)
    let fields := body.getAppArgs
    unless body.isAppOf solvesName && fields.size ≥ 2 do
      throwError "ENTRYPOINT_FORM: expected exactly candidate.Solves problem"
    unless fields[fields.size - 2]! == candidate do
      throwError "ENTRYPOINT_CANDIDATE: Solves names a different candidate"
    let specification := fields[fields.size - 1]!
    unless specification.getAppFn.isConstOf (declaration.getPrefix.str "problem") &&
        specification.getAppArgs == parameters do
      throwError "ENTRYPOINT_BINDERS: problem arguments differ from the shared telescope"
  return domain

/-- Resolve attribute names to unique binder positions. -/
def resolveRoles (parameters : Array Expr) (names : Array Name) : MetaM (Array BinderRole) := do
  let mut roles := #[]
  for name in names do
    if roles.any (·.userName == name) then
      throwError "ENTRYPOINT_ROLE: duplicate role name {name}"
    let mut positions := #[]
    for index in [:parameters.size] do
      if (← parameters[index]!.fvarId!.getDecl).userName == name then
        positions := positions.push index
    unless positions.size == 1 do
      throwError "ENTRYPOINT_ROLE: {name} does not identify one shared binder"
    roles := roles.push ⟨positions[0]!, name⟩
  return roles

/-- All literal list entries are inspected, including entries with zero multiplicity. -/
partial def literalList (expression : Expr) : MetaM (Array Expr) := do
  let expression := administrativeForm expression
  if expression.isAppOfArity ``List.nil 1 then return #[]
  if expression.isAppOfArity ``List.cons 3 then
    let arguments := expression.getAppArgs
    return #[arguments[1]!] ++ (← literalList arguments[2]!)
  throwError "ENTRYPOINT_BUDGET: ofCounts requires a literal list"

/-- Pair fields cannot be obtained by projecting an unreviewed data input. -/
def literalPair (expression : Expr) : MetaM (Expr × Expr) := do
  let expression := administrativeForm expression
  unless expression.isAppOfArity ``Prod.mk 4 do
    throwError "ENTRYPOINT_BUDGET: literal coordinate/count pair required"
  let arguments := expression.getAppArgs
  return (arguments[2]!, arguments[3]!)

end QuantumAlg.Entrypoint
end
