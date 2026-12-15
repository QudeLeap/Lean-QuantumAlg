/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

public import QuantumAlg.Util.Entrypoint.Expression

/-!
# Fixed entrypoint model and family policy

Each recognized model or statistic is identified by its declaration name and
compiler-reported defining module. A new declaration in the same namespace
does not extend these lists. Circuit-family binder roles are permitted only
for the declarations listed in `circuitFamilies`.
-/

open Lean Meta

public meta section
namespace QuantumAlg.Entrypoint

/-- Expected argument kinds of a model constructor listed in `modelRules`. -/
inductive ModelArgument where
  | natural
  | positive
  | boolean
  | signature
  deriving BEq, Inhabited, Repr

/-- A model-constructor rule specifies its defining module, result type and argument kinds. -/
structure ModelRule where
  /-- Fully qualified model-builder declaration admitted by this rule. -/
  declaration : Name
  /-- Required compiler-reported defining module of the builder. -/
  owner : Name
  /-- Required model type returned by the builder. -/
  resultType : Name
  /-- Expected kind of each model-constructor argument, in application order. -/
  arguments : Array ModelArgument
  deriving Inhabited, Repr

/-- Model leaves with fixed native semantics or externally interpreted query signatures. -/
def modelRules : Array ModelRule := #[
  ⟨`QuantumAlg.AlgorithmGate.model, `QuantumAlg.Components.GateModel.Algorithm,
    `QuantumAlg.GateModel, #[]⟩,
  ⟨`QuantumAlg.CliffordTGate.model, `QuantumAlg.Components.GateModel.CliffordT,
    `QuantumAlg.GateModel, #[]⟩,
  ⟨`QuantumAlg.FourierGate.model, `QuantumAlg.Components.GateModel.Fourier,
    `QuantumAlg.GateModel, #[]⟩,
  ⟨`QuantumAlg.SemiclassicalFourierGate.model,
    `QuantumAlg.Components.GateModel.SemiclassicalFourier, `QuantumAlg.GateModel, #[]⟩,
  ⟨`QuantumAlg.OracleModel.empty, `QuantumAlg.Core.Base.Oracle.Model,
    `QuantumAlg.OracleModel, #[]⟩,
  ⟨`QuantumAlg.ShortDLP.declaredModelWithWidths, `QuantumAlg.Primitives.ShortDLP.Oracle.Declared,
    `QuantumAlg.OracleModel, #[.natural, .natural, .natural, .natural]⟩,
  ⟨`QuantumAlg.ClassicalOpModel.empty, `QuantumAlg.Core.Base.Classical.Model,
    `QuantumAlg.ClassicalOpModel, #[]⟩,
  ⟨`QuantumAlg.BitWord.model, `QuantumAlg.Components.Classical.Model.BitWord,
    `QuantumAlg.ClassicalOpModel, #[]⟩,
  ⟨`QuantumAlg.ClassicalOracleModel.empty, `QuantumAlg.Core.Base.Classical.Oracle,
    `QuantumAlg.ClassicalOracleModel, #[]⟩,
  ⟨`QuantumAlg.XorOracle.model, `QuantumAlg.Components.Oracle.Xor.Model,
    `QuantumAlg.OracleModel, #[.natural]⟩,
  ⟨`QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.model,
    `QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Model,
    `QuantumAlg.OracleModel, #[.natural, .natural]⟩,
  ⟨`QuantumAlg.UnitarySource.model, `QuantumAlg.Components.Oracle.UnitarySource.Model,
    `QuantumAlg.OracleModel, #[.natural, .boolean, .boolean, .boolean]⟩,
  ⟨`QuantumAlg.ProjectedSignal.model, `QuantumAlg.Components.Oracle.ProjectedSignal,
    `QuantumAlg.OracleModel, #[.natural, .boolean]⟩,
  ⟨`QuantumAlg.AmplitudeAmplificationSource.model,
    `QuantumAlg.Components.Oracle.AmplitudeAmplification, `QuantumAlg.OracleModel,
    #[.natural, .boolean, .boolean]⟩,
  ⟨`QuantumAlg.LCUOracle.model, `QuantumAlg.Components.Oracle.LCU,
    `QuantumAlg.OracleModel, #[.natural, .natural]⟩,
  ⟨`QuantumAlg.QSP.MultiQubit.QPPOracle.model, `QuantumAlg.Components.Oracle.QPP,
    `QuantumAlg.OracleModel, #[.natural]⟩,
  ⟨`QuantumAlg.TimeEvolutionOracle.model, `QuantumAlg.Components.Oracle.TimeEvolution,
    `QuantumAlg.OracleModel, #[.signature, .boolean]⟩]

/-- The Shor declaration admits only its exact ordinary modular-exponentiation coordinate. -/
def isModelCoordinate (declaration owner : Name) : Bool :=
  if owner == `QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Model then
    declaration ==
      `QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Coordinate.modularExponentiation
  else modelRules.any (·.owner == owner)

/-- Only these eight mathematical families may declare family-role data. -/
def circuitFamilies : Array (Name × Name) := #[
  (`QuantumAlg.Primitives.Trotter.PauliRotation, `QuantumAlg.Trotter.PauliRotation.main),
  (`QuantumAlg.Primitives.Trotter.Circuit, `QuantumAlg.Trotter.SymmetricSimulation.main),
  (`QuantumAlg.Primitives.QSP.MultiQubit.QPP, `QuantumAlg.QSP.MultiQubit.QPP.Witness.main),
  (`QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Endpoint.Projected,
    `QuantumAlg.QSP.MultiQubit.QSVT.Witness.Projected.main),
  (`QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Endpoint.Complex,
    `QuantumAlg.QSP.MultiQubit.QSVT.Witness.HermitianComplex.main),
  (`QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Endpoint.Real,
    `QuantumAlg.QSP.MultiQubit.QSVT.Witness.HermitianRealParity.main),
  (`QuantumAlg.Primitives.QSP.SingleQubit.Chebyshev.Execution,
    `QuantumAlg.ReflectionBasedQuantumSignalProcessing.Execution.main),
  (`QuantumAlg.Primitives.Trotter.Hubbard, `QuantumAlg.FermiHubbard.PlaqSimulation.main)]

/-- A family statistic is identified by its declaration, defining module,
family-argument position and application arity. -/
structure StatisticRule where
  /-- Fully qualified family-statistic declaration admitted by this rule. -/
  declaration : Name
  /-- Required compiler-reported defining module of the statistic. -/
  owner : Name
  /-- Zero-based argument position occupied by the mathematical family. -/
  familyArgument : Nat
  /-- Exact application arity expected before reduction. -/
  arity : Nat
  deriving Inhabited, Repr

/-- Supported Pauli weights, active-term counts and letter-count statistics. -/
def statisticRules : Array StatisticRule := #[
  ⟨`QuantumAlg.PauliString.weight, `QuantumAlg.Components.Pauli.String, 1, 2⟩,
  ⟨`QuantumAlg.Trotter.pauliLetterCount,
    `QuantumAlg.Primitives.Trotter.PauliRotation.Cost, 1, 3⟩,
  ⟨`QuantumAlg.Trotter.activeCount, `QuantumAlg.Primitives.Trotter.Circuit.Cost, 1, 2⟩,
  ⟨`QuantumAlg.Trotter.weightSum, `QuantumAlg.Primitives.Trotter.Circuit.Cost, 1, 2⟩,
  ⟨`QuantumAlg.Trotter.letterSum, `QuantumAlg.Primitives.Trotter.Circuit.Cost, 1, 3⟩]

/-- Literal Pauli-letter arguments of the listed letter-count statistics. -/
def statisticCoordinateConstructors : Array (Name × Name) := #[
  (`QuantumAlg.PauliLetter.i, `QuantumAlg.Components.Pauli.Letter),
  (`QuantumAlg.PauliLetter.x, `QuantumAlg.Components.Pauli.Letter),
  (`QuantumAlg.PauliLetter.y, `QuantumAlg.Components.Pauli.Letter),
  (`QuantumAlg.PauliLetter.z, `QuantumAlg.Components.Pauli.Letter)]

/-- Every constant here carries runtime construction or execution capability. -/
def executionCapabilities : Array Name := #[
  `QuantumAlg.Algorithm, `QuantumAlg.AlgorithmRun, `QuantumAlg.Circuit,
  `QuantumAlg.UnitaryCircuit, `QuantumAlg.UnitarySequence, `QuantumAlg.UnitaryLeaf,
  `QuantumAlg.Problem, `QuantumAlg.ResourceBudget, `QuantumAlg.ExecutionModel,
  `QuantumAlg.ClassicalOpModel, `QuantumAlg.ClassicalOracleModel, `QuantumAlg.OracleModel,
  `QuantumAlg.GateModel, `QuantumAlg.OracleModel.WordQuery]

/-- Confirm the declaration name and defining module required by a rule. -/
def requireOwner (declaration owner : Name) : CoreM Unit := do
  let env ← getEnv
  unless env.contains declaration && definingOwner env declaration == owner do
    throwError "ENTRYPOINT_POLICY: defining module differs for {declaration}"

/-- Canonical arithmetic instances come from fixed Lean/Mathlib dependency code. -/
def isArithmeticOwner (owner : Name) : Bool :=
  (`Init).isPrefixOf owner || (`Mathlib).isPrefixOf owner

/-- Inspect the actual instance term before any instance-body reduction.

Constructing a local class record or naming an endpoint-owned instance fails,
even if the resulting operation is definitionally equal to the standard one.
-/
partial def checkInstanceTerm (expression : Expr) : MetaM Unit := do
  let expression := administrativeForm expression
  if ← isProof expression then return
  match expression with
  | .const declaration _ =>
      let env ← getEnv
      unless isArithmeticOwner (definingOwner env declaration) do
        throwError "ENTRYPOINT_INSTANCE: unapproved instance component {declaration}"
      if let some (.ctorInfo info) := env.find? declaration then
        if isClass env info.induct then
          throwError "ENTRYPOINT_INSTANCE: a constructed {info.induct} instance is forbidden"
  | .app function argument =>
      checkInstanceTerm function
      let type ← inferType argument
      if ← isProp type then return
      if ← forallTelescopeReducing type (fun _ result => pure result.isSort) then return
      match administrativeForm argument with
      | .sort _ => return
      | .lit (.natVal _) => return
      | .fvar _ =>
          unless (← whnfR type).isConstOf ``Nat do
            throwError "ENTRYPOINT_INSTANCE: instance-local data is forbidden"
      | .forallE .. => return
      | .lam _ _ body _ =>
          unless body.consumeMData.isSort do
            throwError "ENTRYPOINT_INSTANCE: custom function inside instance"
      | argument => checkInstanceTerm argument
  | .lit (.natVal _) | .sort _ => return
  | _ => throwError "ENTRYPOINT_INSTANCE: noncanonical instance expression"

/-- Compare with synthesis without local instance binders, after the syntax check. -/
def checkCanonicalInstance (instanceExpression : Expr) : MetaM Unit := do
  checkInstanceTerm instanceExpression
  let type ← inferType instanceExpression
  let canonical ← withReader (fun context => { context with localInstances := #[] }) do
    synthInstance type
  checkInstanceTerm canonical
  unless ← isDefEq instanceExpression canonical do
    throwError "ENTRYPOINT_INSTANCE: arithmetic operation uses a noncanonical instance"

end QuantumAlg.Entrypoint
end
