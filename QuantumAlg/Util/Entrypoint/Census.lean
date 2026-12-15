/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

public import QuantumAlg.Util.Entrypoint.Validation

/-!
# Checking entrypoint records against a caller-supplied module inventory

`CensusRequest` supplies two scopes: `owners` lists defining modules to inspect,
and `entries` lists declaration names with their expected defining modules and
contract categories. The caller supplies the intended scope; the checker does
not discover source files or establish that the inventory covers a whole package.
Imported modules need `import all` metadata so declaration kinds can be inspected.

The `executable` category requires a checked executable contract. The
`circuit_family` category additionally permits the binder roles of the fixed
`circuitFamilies` policy. The `theorem` category expects no marker except for
results listed in `conditionalResults`. Ordinary unmarked entries are matched
by name and defining module; they do not produce new `EntryRecord` values.

`readCensusRequest` reads JSON with `owners: string[]` and
`entries: {owner: string, declaration: string, kind: string}[]`. It rejects
repeated modules or declaration names and requires each entry's module to be
listed in `owners`. `validateCensus` rechecks persistent records and searches
the listed modules for missing executable markers. Its result is the matching
persistent record array, not one record per requested mathematical declaration.
Neither operation executes an algorithm or proves its resource bounds.
-/

open Lean Meta Elab Command

public meta section
namespace QuantumAlg.Entrypoint

/-- A caller-supplied declaration expectation, compared with the imported Lean environment. -/
structure ExpectedEntry where
  /-- Module that Lean reports as the declaration's original defining module. -/
  owner : Name
  /-- Fully qualified Lean declaration name to locate in the environment. -/
  declaration : Name
  /-- Expected category: checked executable, listed circuit family, or mathematical result.
The last category is unmarked unless the declaration is listed in `conditionalResults`. -/
  kind : ContractKind
  deriving BEq, Inhabited, Repr

/-- Modules to inspect and declaration expectations to reconcile against their persistent markers.
The two arrays serve different purposes; entries need not list every declaration in the modules. -/
structure CensusRequest where
  /-- Defining modules whose public declarations and persistent records are inspected.
Imported modules require `import all`; the caller is responsible for selecting the full scope. -/
  owners : Array Name
  /-- Declaration-name/module/category expectations, including unmarked mathematical results.
This array is input to validation; it is not the returned marker-record array. -/
  entries : Array ExpectedEntry
  deriving Inhabited, Repr

/-- Lean parses qualified and escaped identifiers in request data. -/
def parseRequestName (text : String) : CommandElabM Name := do
  let stx ← liftIO <| IO.ofExcept (Parser.runParserCategory (← getEnv) `term text)
  unless stx.isIdent do
    throwError "ENTRYPOINT_CENSUS: expected identifier, got {text}"
  return stx.getId

/-- Decode exactly one of the three supported contract-classification names. -/
def parseKind (text : String) : CommandElabM ContractKind := do
  match text with
  | "executable" => return .executable
  | "circuit_family" => return .circuitFamily
  | "theorem" => return .theoremResult
  | _ => throwError "ENTRYPOINT_CENSUS: unknown contract kind {text}"

/-- Read the JSON request schema described above, parse Lean names, reject duplicate names,
and require every expected declaration's module to occur in the module list. -/
def readCensusRequest (path : System.FilePath) : CommandElabM CensusRequest := do
  let text ← liftIO <| IO.FS.readFile path
  let json ← liftIO <| IO.ofExcept (Json.parse text)
  let ownerValues ← liftIO <| IO.ofExcept (json.getObjValAs? (Array String) "owners")
  let mut owners := #[]
  let mut seen : NameSet := {}
  for text in ownerValues do
    let owner ← parseRequestName text
    if seen.contains owner then
      throwError "ENTRYPOINT_CENSUS: duplicate module in request: {owner}"
    owners := owners.push owner
    seen := seen.insert owner
  let entryArray ← liftIO <| IO.ofExcept (json.getObjVal? "entries")
  let values ← liftIO <| IO.ofExcept entryArray.getArr?
  let mut entries := #[]
  for value in values do
    let owner ← parseRequestName (← liftIO <| IO.ofExcept (value.getObjValAs? String "owner"))
    let declaration ← parseRequestName
      (← liftIO <| IO.ofExcept (value.getObjValAs? String "declaration"))
    let kind ← parseKind (← liftIO <| IO.ofExcept (value.getObjValAs? String "kind"))
    unless seen.contains owner do
      throwError "ENTRYPOINT_CENSUS: expected module is absent from the request module list"
    if entries.any (·.declaration == declaration) then
      throwError "ENTRYPOINT_CENSUS: duplicate expected declaration: {declaration}"
    entries := entries.push ⟨owner, declaration, kind⟩
  return ⟨owners, entries⟩

private def validatedRecords (owners : Array Name) : MetaM (Array EntryRecord) := do
  requireFullOwnerData owners
  let env ← getEnv
  for owner in owners do
    unless owner == env.mainModule || (env.getModuleIdx? owner).isSome do
      throwError "ENTRYPOINT_CENSUS: defining module {owner} was not imported"
  let actual := (entryRecords.getState env).filter (fun record =>
    owners.contains record.owner)
  for record in actual do
    unless (actual.filter (·.declaration == record.declaration)).size == 1 do
      throwError "ENTRYPOINT_CENSUS: duplicate persistent record for {record.declaration}"
    revalidateRecord record
  return actual

private def checkInventory (owners : Array Name) (actual : Array EntryRecord) : MetaM Unit := do
  for conditional in conditionalResults do
    if owners.contains conditional.1 then
      unless actual.any (fun record => record.owner == conditional.1 &&
          record.declaration == conditional.2 && record.kind == .theoremResult) do
        throwError "ENTRYPOINT_CENSUS: required conditional result is absent"
  for owner in owners do checkOwnerSurface owner actual
  checkPublicCensus owners actual

/-- Audit real compiled markers and every public declaration in the supplied defining modules. -/
def validateInventory (owners : Array Name) : MetaM (Array EntryRecord) := withoutExporting do
  let actual ← validatedRecords owners
  checkInventory owners actual
  return actual

/-- Match expected declarations to real compiled markers and check the complete owner's surface. -/
def validateCensus (request : CensusRequest) : MetaM (Array EntryRecord) := withoutExporting do
  let actual ← validatedRecords request.owners
  let env ← getEnv
  for record in actual do
    let some expected := request.entries.find? (·.declaration == record.declaration)
      | throwError "ENTRYPOINT_CENSUS: no request entry for marked declaration {record.declaration}"
    unless expected.owner == record.owner && expected.kind == record.kind do
      throwError "ENTRYPOINT_CENSUS: expected module or category differs for {record.declaration}"
  for expected in request.entries do
    unless env.contains expected.declaration &&
        definingOwner env expected.declaration == expected.owner do
      throwError "ENTRYPOINT_CENSUS: expected declaration is absent or its defining module differs"
    let matchingRecords := actual.filter (·.declaration == expected.declaration)
    let conditional := conditionalResults.contains (expected.owner, expected.declaration)
    if expected.kind != .theoremResult || conditional then
      unless matchingRecords.size == 1 do
        throwError "ENTRYPOINT_CENSUS: missing checked record for {expected.declaration}"
    else unless matchingRecords.isEmpty do
      throwError "ENTRYPOINT_CENSUS: ordinary mathematical result has an unexpected marker"
  checkInventory request.owners actual
  return actual

/-- Log all imported persistent entrypoint records as `ENTRYPOINT_CATALOG` JSON. -/
elab "#entrypoints" : command => do
  let records := entryRecords.getState (← getEnv)
  logInfo m!"ENTRYPOINT_CATALOG {(Json.arr (records.map entryJson)).compress}"

private def logCensus (marker : String) (request : CensusRequest)
    (records : Array EntryRecord) : CommandElabM Unit := do
  let report := Json.mkObj [
    ("owner_count", toJson request.owners.size),
    ("selected_count", toJson request.entries.size),
    ("catalog", Json.arr (records.map entryJson)),
    ("status", toJson ("passed" : String))]
  logInfo m!"{marker} {report.compress}"

/-- Inventory the full compiled owner set independently of registry categories. -/
elab "#entrypoints_inventory " path:str : command => do
  let request ← readCensusRequest path.getString
  unless request.entries.isEmpty do
    throwError "ENTRYPOINT_CENSUS: inventory requests cannot supply registry expectations"
  let records ← liftTermElabM <| validateInventory request.owners
  logCensus "ENTRYPOINT_INVENTORY" request records

/-- Read a request file, validate it and log `ENTRYPOINT_CENSUS` JSON with counts and records.
A validation failure is an elaboration error; the local missing-marker lint option
is not consulted. -/
elab "#entrypoints_check " path:str : command => do
  let request ← readCensusRequest path.getString
  let records ← liftTermElabM <| validateCensus request
  logCensus "ENTRYPOINT_CENSUS" request records

end QuantumAlg.Entrypoint
end
