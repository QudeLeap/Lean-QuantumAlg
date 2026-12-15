/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

public import Lean

/-!
# Checked executable-entrypoint metadata

The bootstrap depends only on Lean. Core names are inspected as declaration
metadata after Core has been imported by the module being checked.
-/

open Lean Meta Elab Command

public meta section
namespace QuantumAlg.Entrypoint

/-- Categories of declarations handled by the entrypoint validator. -/
inductive ContractKind where
  /-- An independently specified executable algorithm. -/
  | executable
  /-- An executable family with explicit mathematical parameters. -/
  | circuitFamily
  /-- A mathematical result, including a conditional construction theorem. -/
  | theoremResult
  deriving BEq, Inhabited, Repr

/-- The declared role of one position in the shared dependent telescope. -/
structure BinderRole where
  /-- Zero-based position in the complete dependent binder telescope. -/
  position : Nat
  /-- Original user-facing binder name at that position. -/
  userName : Name
  deriving BEq, Inhabited, Repr

/-- Metadata is persisted only after the declaration has passed validation. -/
structure EntryRecord where
  /-- Compiler-reported defining module of the checked declaration. -/
  owner : Name
  /-- Fully qualified name of the checked entrypoint. -/
  declaration : Name
  /-- Independent problem declaration for an executable contract. -/
  problem : Option Name
  /-- Checked executable, mathematical-family or theorem classification. -/
  kind : ContractKind
  /-- Explicit mathematical-family roles in the shared telescope. -/
  family : Array BinderRole := #[]
  /-- Explicit precision roles in the shared telescope. -/
  precision : Array BinderRole := #[]
  /-- Head declaration of the existential algorithm candidate, when named. -/
  candidateHead : Option Name := none
  /-- Explanation attached to a result listed in the conditional-result policy. -/
  exemptReason : Option String := none
  deriving BEq, Inhabited, Repr

/-- Checked entrypoint records retained across imported environments. -/
initialize entryRecords : SimplePersistentEnvExtension EntryRecord (Array EntryRecord) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun imports => imports.foldl (· ++ ·) #[] }

/-- Enable module-end detection of executable-shaped public results without a checked marker.
The local check is enabled by default. Explicit markers are always validated. -/
register_option quantumalg.entrypoint.enforce : Bool := {
  defValue := true
  descr := "require every executable-shaped public main to carry a checked entrypoint marker" }

/-- Declaration names are data, so this module creates no import cycle with Core. -/
def algorithmName : Name := `QuantumAlg.Algorithm
/-- The independent problem type inspected without importing Core. -/
def problemName : Name := `QuantumAlg.Problem
/-- The algorithm correctness and resource predicate inspected by name. -/
def solvesName : Name := `QuantumAlg.Algorithm.Solves
/-- The independent resource-budget structure inspected by name. -/
def budgetName : Name := `QuantumAlg.ResourceBudget

/-- The module that originally defined a declaration, including the current module. -/
def definingOwner (env : Environment) (declaration : Name) : Name :=
  match (env.setExporting false).getModuleIdxFor? declaration with
  | some index => env.header.modules[index]!.module
  | none => env.mainModule

/--
Imported declarations retain their defining visibility under private imports.
Lean encodes explicit and module-default private declarations with private names;
internal and reserved generated names are excluded. Local declarations additionally
require membership in their own exported environment.
-/
def isPublicDeclaration (env : Environment) (declaration : Name) : Bool :=
  let complete := env.setExporting false
  -- A private import hides the parent's exposed body from the exporting view used by
  -- isReservedName. Recover only imported theorem names linked by Lean's equation-name
  -- relation to a safe definition from the same original module.
  let importedEquation := match complete.getModuleIdxFor? declaration,
      complete.find? declaration, declFromEqLikeName complete declaration with
    | some index, some (.thmInfo _), some (parent, _) =>
        declaration.getPrefix == parent && complete.getModuleIdxFor? parent == some index
    | _, _, _ => false
  !isPrivateName declaration && !declaration.isInternalOrNum &&
    !isReservedName complete declaration && !importedEquation &&
    match complete.getModuleIdxFor? declaration with
    | some _ => complete.contains declaration
    | none => (env.setExporting true).contains declaration

/-- Require full imported module data to distinguish theorem declarations from exported axioms. -/
def requireFullOwnerData (owners : Array Name) : CoreM Unit := do
  let env ← getEnv
  for owner in owners do
    if let some index := env.getModuleIdx? owner then
      if env.header.moduleData[index]!.isModule && !env.header.modules[index]!.importAll then
        throwError "ENTRYPOINT_CENSUS_IMPORT: import all {owner} to inspect declaration kinds"

/-- The five conditional results are a closed policy, not an extensible attribute list. -/
def conditionalResults : Array (Name × Name) := #[
  (`QuantumAlg.Algorithms.Simon.FixedSample.Solves, `QuantumAlg.SimonsProblem.main),
  (`QuantumAlg.Primitives.ZReset.Endpoint, `QuantumAlg.ZReset.Owned.main),
  (`QuantumAlg.Core.Algorithm.Unitary.Owned, `QuantumAlg.UnitaryExecution.Owned.main),
  (`QuantumAlg.Core.Algorithm.Unitary.Owned.Binary, `QuantumAlg.UnitaryExecution.Owned.Binary.main),
  (`QuantumAlg.Core.Algorithm.Unitary.Approximate.Owned,
    `QuantumAlg.UnitaryExecution.ApproximateOwned.main)]

/-- A marker cannot be applied retrospectively to an imported or private declaration. -/
def requireLocalPublicTheorem (declaration : Name) : CoreM Name := do
  let env ← getEnv
  unless definingOwner env declaration == env.mainModule &&
      (env.getModuleIdxFor? declaration).isNone do
    throwError "ENTRYPOINT_OWNER: mark {declaration} in its defining module"
  unless isPublicDeclaration env declaration do
    throwError "ENTRYPOINT_VISIBILITY: {declaration} must be public"
  -- A public theorem's exported interface is an axiom; its complete local
  -- declaration retains the theorem kind and proof.
  let some (.thmInfo _) := (env.setExporting false).find? declaration
    | throwError "ENTRYPOINT_DECLARATION: {declaration} must be a theorem"
  unless declaration.getString! == "main" do
    throwError "ENTRYPOINT_DECLARATION: an entrypoint's final name must be main"
  return env.mainModule

/-- There is exactly one checked classification for each declaration. -/
def rejectDuplicateMarker (declaration : Name) : CoreM Unit := do
  if (entryRecords.getState (← getEnv)).any (·.declaration == declaration) then
    throwError "ENTRYPOINT_DUPLICATE: {declaration} already has a marker"

/-- JSON uses ordinary strings and positions, never serialized Lean expressions. -/
def contractKindString : ContractKind → String
  | .executable => "executable"
  | .circuitFamily => "circuit_family"
  | .theoremResult => "theorem"

/-- Serialize one telescope role without serializing its Lean expression. -/
def roleJson (role : BinderRole) : Json := Json.mkObj [
  ("position", toJson role.position), ("name", toJson role.userName.toString)]

/-- Encode the defining module, contract category, binder roles and named candidate as JSON. -/
def entryJson (record : EntryRecord) : Json := Json.mkObj [
  ("owner", toJson record.owner.toString),
  ("declaration", toJson record.declaration.toString),
  ("problem", toJson (record.problem.map Name.toString)),
  ("kind", toJson (contractKindString record.kind)),
  ("family", Json.arr (record.family.map roleJson)),
  ("precision", Json.arr (record.precision.map roleJson)),
  ("candidate_head", toJson (record.candidateHead.map Name.toString)),
  ("exempt_reason", toJson record.exemptReason)]

end QuantumAlg.Entrypoint
end
