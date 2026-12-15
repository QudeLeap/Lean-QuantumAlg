/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

public import QuantumAlg.Util.Entrypoint.Models

/-!
# Entrypoint validation against Lean declaration metadata

The validator checks the signature, defining module, execution capabilities,
model and independent-budget syntax before constructing an `EntryRecord`.
`revalidateRecord` repeats these checks against the imported declarations when
a persistent record is consumed.
-/

open Lean Meta

public meta section
namespace QuantumAlg.Entrypoint

/-- Scan declaration types and data definitions, including opaque type families.

Proof values are deliberately ignored: their stated propositions, not their
implementation proofs, determine whether a parameter grants execution capability.
Opaque declarations returning data or types are inspected through ConstantInfo;
opacity is not permission to hide an Algorithm behind a certificate name.
-/
partial def checkCapabilities (expression : Expr) (seen : NameSet := {})
    (fuel : Nat := 16384) : MetaM NameSet := do
  if fuel == 0 then
    throwError "ENTRYPOINT_CAPABILITY: type inspection exhausted its structural budget"
  match expression.consumeMData with
  | .const declaration _ =>
      if executionCapabilities.contains declaration then
        throwError "ENTRYPOINT_CAPABILITY: binder carries {declaration}"
      if seen.contains declaration then return seen
      let seen := seen.insert declaration
      let environment ← getEnv
      let some info := environment.checked.get.find? declaration <|>
          environment.find? declaration
        | throwError "ENTRYPOINT_CAPABILITY: unavailable declaration {declaration}"
      match info with
      | .defnInfo info =>
          let seen ← checkCapabilities info.type seen (fuel - 1)
          if ← isProp info.type then return seen
          checkCapabilities info.value seen (fuel - 1)
      | .opaqueInfo info =>
          let seen ← checkCapabilities info.type seen (fuel - 1)
          if ← isProp info.type then return seen
          checkCapabilities info.value seen (fuel - 1)
      | .axiomInfo info =>
          let seen ← checkCapabilities info.type seen (fuel - 1)
          -- Imported opaque type families may expose only their type. Such a
          -- family cannot be certified capability-free without its definition.
          if ← forallTelescopeReducing info.type (fun _ result => pure result.isSort) then
            throwError "ENTRYPOINT_CAPABILITY: unavailable type-family body {declaration}"
          return seen
      | .inductInfo info =>
          let mut seen ← checkCapabilities info.type seen (fuel - 1)
          for constructor in info.ctors do
            let constructor ← getConstInfo constructor
            seen ← checkCapabilities constructor.type seen (fuel - 1)
          return seen
      | _ => checkCapabilities info.type seen (fuel - 1)
  | .app function argument =>
      let seen ← checkCapabilities function seen (fuel - 1)
      checkCapabilities argument seen (fuel - 1)
  | .forallE _ domain body _ | .lam _ domain body _ =>
      let seen ← checkCapabilities domain seen (fuel - 1)
      checkCapabilities body seen (fuel - 1)
  | .letE _ type value body _ =>
      let seen ← checkCapabilities type seen (fuel - 1)
      let seen ← checkCapabilities value seen (fuel - 1)
      checkCapabilities body seen (fuel - 1)
  | .proj _ _ value => checkCapabilities value seen (fuel - 1)
  | .fvar id => checkCapabilities (← id.getDecl).type seen (fuel - 1)
  | .mvar _ => throwError "ENTRYPOINT_CAPABILITY: unresolved binder metavariable"
  | _ => return seen

/-- Audit only outer parameter domains, retaining the original unnormalized types.

The result's Problem and its specification-only Witness are not compile-time
parameters. Inspecting the entire result would reject legitimate input stores,
state specifications, and arbitrary reference extensions.
-/
def checkTelescopeCapabilities (type : Expr) : MetaM Unit :=
  forallTelescope type fun parameters _ => do
    let mut seen : NameSet := {}
    for parameter in parameters do
      seen ← checkCapabilities (← parameter.fvarId!.getDecl).type seen

/-- Both signatures are audited before dependent definitional equality is used.

A named type on the problem side must not disappear merely because it reduces
to the type written on the main side. This includes dead lets and aliases that
mention construction or execution capability before reducing to a size type.
-/
def withCheckedSharedBinders {α : Type} (mainType problemType : Expr)
    (visit : Array Expr → Expr → Expr → MetaM α) : MetaM α := do
  checkTelescopeCapabilities mainType
  checkTelescopeCapabilities problemType
  withSharedBinders mainType problemType visit

private def isRetainedSampler (owner declaration : Name) : Bool :=
  owner == `QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Endpoint.Contract &&
    declaration == `QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Retained.main

/-- Check the raw retained sampler telescope before any definitional comparison. -/
private def requireRetainedSamplerTelescope (parameters : Array Expr) :
    MetaM RetainedSamplerParameters := do
  unless parameters.size == 5 do
    throwError "ENTRYPOINT_BINDERS: expected the original retained sampler telescope"
  let model := parameters[0]!
  let selection := parameters[1]!
  let caller := parameters[2]!
  let modulus := parameters[3]!
  let certificate := parameters[4]!
  let modelLocal ← model.fvarId!.getDecl
  let selectionLocal ← selection.fvarId!.getDecl
  let callerLocal ← caller.fvarId!.getDecl
  let modulusLocal ← modulus.fvarId!.getDecl
  let certificateLocal ← certificate.fvarId!.getDecl
  let selectedName := `QuantumAlg.BitWord.Selected
  let callerName := `QuantumAlg.RuntimeCtx
  let kindName := `QuantumAlg.ExecutionModel.kind
  requireOwner `QuantumAlg.ExecutionModel `QuantumAlg.Core.Base.Model
  requireOwner selectedName `QuantumAlg.Components.Classical.Model.BitWord.Selection
  requireOwner callerName `QuantumAlg.Core.Base.Accounting.Context
  requireOwner kindName `QuantumAlg.Core.Base.Model
  unless modelLocal.binderInfo == .implicit &&
      modelLocal.type.consumeMData.isConstOf `QuantumAlg.ExecutionModel do
    throwError "ENTRYPOINT_BINDERS: expected the retained sampler's implicit ambient model"
  unless selectionLocal.binderInfo.isInstImplicit &&
      selectionLocal.type.consumeMData == mkApp (mkConst selectedName) model do
    throwError "ENTRYPOINT_BINDERS: expected exactly BitWord.Selected of the ambient model"
  unless callerLocal.binderInfo.isExplicit && callerLocal.type.consumeMData ==
      mkApp (mkConst callerName) (mkApp (mkConst kindName) model) do
    throwError "ENTRYPOINT_BINDERS: expected the original live runtime context"
  unless modulusLocal.binderInfo.isExplicit && modulusLocal.type.consumeMData.isConstOf ``Nat do
    throwError "ENTRYPOINT_BINDERS: expected the original modulus index"
  let _ ← checkCapabilities certificateLocal.type
  let expected := mkApp2 (mkConst ``Nat.lt) (mkNatLit 1) modulus
  unless certificateLocal.binderInfo.isExplicit && (← isDefEq certificateLocal.type expected) do
    throwError "ENTRYPOINT_BINDERS: expected the original nontrivial modulus proof"
  return ⟨model, selection, caller, modulus⟩

/-- Only this exact telescope may carry the one existing native word grant. -/
private def withRetainedSamplerBinders {α : Type} (mainType problemType : Expr)
    (visit : Array Expr → Array Expr → Expr → Expr → MetaM α) : MetaM α := do
  let _ ← forallTelescope mainType fun parameters _ => requireRetainedSamplerTelescope parameters
  let _ ← forallTelescope problemType fun parameters _ =>
    requireRetainedSamplerTelescope parameters
  withSharedBinders mainType problemType fun parameters result problemResult =>
    visit parameters parameters result problemResult

private def isSignedOrderFinding (owner declaration : Name) : Bool :=
  owner == `QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.Canonical &&
    declaration == `QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint.Canonical.main

private def isCapacityOrderFinding (owner declaration : Name) : Bool :=
  owner == `QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.Endpoint.Contract &&
    declaration == `QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint.main

private def isClassicalOrderRecovery (owner declaration : Name) : Bool :=
  owner == `QuantumAlg.Algorithms.Classical.Recovery.OrderRecovery.Contract &&
    declaration == `QuantumAlg.ClassicalEndpoints.Recovery.OrderRecovery.main

private def requireModulusCertificate (width spec : Expr) : MetaM Unit := do
  let localSpec ← spec.fvarId!.getDecl
  let expected := mkApp (mkConst `QuantumAlg.ClassicalAlgorithms.Modular.ModulusSpec) width
  requireOwner `QuantumAlg.ClassicalAlgorithms.Modular.ModulusSpec
    `QuantumAlg.Util.Classical.Modular.Basic
  unless localSpec.binderInfo.isExplicit && (← isDefEq localSpec.type expected) do
    throwError "ENTRYPOINT_BINDERS: expected the original modulus specification"

/-- The signed order result keeps the original argument order of both public signatures. -/
private def withOrderFindingBinders {α : Type} (signed : Bool) (mainType problemType : Expr)
    (visit : Array Expr → Array Expr → Expr → Expr → MetaM α) : MetaM α := do
  unless signed do
    return ← withCheckedSharedBinders mainType problemType fun parameters result problemResult =>
      visit parameters parameters result problemResult
  checkTelescopeCapabilities mainType
  checkTelescopeCapabilities problemType
  forallTelescope mainType fun parameters result => do
    unless parameters.size == 3 do
      throwError "ENTRYPOINT_BINDERS: expected the original signed order-finding telescope"
    let problemParameters := #[parameters[0]!, parameters[2]!, parameters[1]!]
    let mut remaining := problemType
    for parameter in problemParameters do
      let .forallE _ domain body binderInfo := remaining.consumeMData
        | throwError "ENTRYPOINT_BINDERS: incomplete signed order-finding problem telescope"
      let actual ← parameter.fvarId!.getDecl
      unless binderInfo == actual.binderInfo && (← isDefEq domain actual.type) do
        throwError "ENTRYPOINT_BINDERS: incompatible signed order-finding problem parameter"
      remaining := body.instantiate1 parameter
    if remaining.consumeMData.isForall then
      throwError "ENTRYPOINT_BINDERS: excess signed order-finding problem parameter"
    visit parameters problemParameters result remaining

private def isNativeExponentiation (owner declaration : Name) : Bool :=
  owner == `QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Endpoint &&
    declaration == `QuantumAlg.MAU.Exponentiation.Gidney.main

private def isControlledPointAddition (owner declaration : Name) : Bool :=
  owner == `QuantumAlg.Primitives.EllipticCurve.PointAddition.Endpoint &&
    declaration == `QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ControlledPointAddition.main

/-- The two mathematical side conditions do not supply any executable parameters. -/
private def withControlledPointAdditionBinders {α : Type} (mainType problemType : Expr)
    (visit : Array Expr → Array Expr → Expr → Expr → MetaM α) : MetaM α := do
  checkTelescopeCapabilities mainType
  checkTelescopeCapabilities problemType
  forallTelescope mainType fun parameters result => do
    unless parameters.size == 6 do
      throwError "ENTRYPOINT_BINDERS: controlled point addition requires its original signature"
    let params := parameters[0]!
    let parameterType :=
      `QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.VariableModularMul.Parameters
    requireOwner parameterType
      `QuantumAlg.Primitives.EllipticCurve.Arithmetic.VariableModularMultiplication
    unless (← params.fvarId!.getDecl).binderInfo.isInstImplicit &&
        (← inferType params).isConstOf parameterType do
      throwError "ENTRYPOINT_BINDERS: expected the original fitted arithmetic parameters"
    for index in [1, 2] do
      unless ← isProp (← inferType parameters[index]!) do
        throwError "ENTRYPOINT_BINDERS: expected mathematical side conditions"
    let arguments := #[params, parameters[3]!, parameters[4]!, parameters[5]!]
    let mut remaining := problemType
    for argument in arguments do
      let .forallE _ domain body binderInfo := remaining.consumeMData
        | throwError "ENTRYPOINT_BINDERS: incomplete controlled point-addition problem"
      let actual ← argument.fvarId!.getDecl
      unless binderInfo == actual.binderInfo && (← isDefEq domain actual.type) do
        throwError "ENTRYPOINT_BINDERS: mismatched controlled point-addition problem argument"
      remaining := body.instantiate1 argument
    if remaining.consumeMData.isForall then
      throwError "ENTRYPOINT_BINDERS: unexpected controlled point-addition argument"
    visit parameters arguments result remaining

/-- Read the applied problem of the original result before checking every argument. -/
private def exponentiationProblemArguments (declaration : Name) (result : Expr) :
    MetaM (Array Expr) := do
  let result ← whnfR result
  unless result.isAppOfArity ``Exists 2 do
    throwError "ENTRYPOINT_FORM: expected the original exponentiation existential"
  let fields := result.getAppArgs
  withLocalDeclD `candidate fields[0]! fun candidate => do
    let body ← whnfR (mkApp fields[1]! candidate)
    unless body.isAppOf solvesName do
      throwError "ENTRYPOINT_FORM: expected the original exponentiation Solves"
    let spec := body.getAppArgs.back!
    unless spec.getAppFn.isConstOf (declaration.getPrefix.str "problem") do
      throwError "ENTRYPOINT_BINDERS: exponentiation must use its original problem"
    return spec.getAppArgs

/-- The natural public entry specializes the original fitted unit contract. -/
private def withExponentiationBinders {α : Type} (declaration : Name) (mainType problemType : Expr)
    (visit : Array Expr → Array Expr → Expr → Expr → MetaM α) : MetaM α := do
  checkTelescopeCapabilities mainType
  checkTelescopeCapabilities problemType
  forallTelescope mainType fun parameters result => do
    unless parameters.size == 8 do
      throwError "ENTRYPOINT_BINDERS: expected the original exponentiation telescope"
    let arguments ← exponentiationProblemArguments declaration result
    unless arguments.size == 5 && arguments[0]! == parameters[0]! &&
        arguments[1]! == parameters[1]! do
      throwError "ENTRYPOINT_BINDERS: exponentiation problem must use the original widths"
    let value ← mkAppM ``Fin.val #[arguments[2]!]
    unless ← isDefEq value parameters[2]! do
      throwError "ENTRYPOINT_BINDERS: the fitted modulus must carry the original modulus"
    unless ← isDefEq arguments[3]! parameters[4]! do
      throwError "ENTRYPOINT_BINDERS: mismatched positive modulus proof"
    let canonical ← mkAppM `ZMod.unitOfCoprime #[parameters[3]!, parameters[7]!]
    unless ← isDefEq arguments[4]! canonical do
      throwError "ENTRYPOINT_BINDERS: the unit base must come from the original coprime base"
    let mut remaining := problemType
    for argument in arguments do
      let .forallE _ domain body binderInfo := remaining.consumeMData
        | throwError "ENTRYPOINT_BINDERS: incomplete original exponentiation problem"
      unless binderInfo.isExplicit && (← isDefEq domain (← inferType argument)) do
        throwError "ENTRYPOINT_BINDERS: invalid original exponentiation problem parameter"
      remaining := body.instantiate1 argument
    if remaining.consumeMData.isForall then
      throwError "ENTRYPOINT_BINDERS: extra exponentiation problem parameter"
    visit parameters arguments result remaining

/-- Logical decision evidence is checked as a type, including reducible aliases.
`DecidableEq` reduces to two argument binders, so its normalized head is not a constant. -/
def isLogicalDecisionType (type : Expr) : MetaM Bool := do
  let normalized ← whnfR type
  if normalized.isAppOfArity ``Decidable 1 then return true
  forallTelescopeReducing normalized fun parameters _ => do
    unless parameters.size == 2 do return false
    let carrier ← inferType parameters[0]!
    let expected ← mkAppM ``DecidableEq #[carrier]
    isDefEq type expected

/-- Role declarations cannot overlap or smuggle execution-valued parameters. -/
def classifyBinders (parameters : Array Expr) (family precision : Array BinderRole) :
    MetaM GrammarContext := do
  let mut context : GrammarContext := {}
  let mut seen : NameSet := {}
  for role in family do
    if precision.any (·.position == role.position) then
      throwError "ENTRYPOINT_ROLE: family and precision roles overlap"
  for index in [:parameters.size] do
    let parameter := parameters[index]!
    let declaration ← parameter.fvarId!.getDecl
    let type ← whnfR declaration.type
    seen ← checkCapabilities declaration.type seen
    if family.any (·.position == index) then
      unless !(← isProp declaration.type) do
        throwError "ENTRYPOINT_ROLE: mark mathematical data, not proof binders, as family"
      context := { context with family := context.family.push parameter.fvarId! }
    else if precision.any (·.position == index) then
      unless ← isDefEq declaration.type (mkConst `Real) do
        throwError "ENTRYPOINT_ROLE: precision must be a real parameter"
      context := { context with precision := context.precision.push parameter.fvarId! }
    else if type.isConstOf ``Nat then
      context := { context with naturals := context.naturals.push parameter.fvarId! }
    else if ← isDefEq declaration.type (mkConst `PNat) then
      context := { context with positives := context.positives.push parameter.fvarId! }
    else if type.isAppOfArity ``Fin 1 then
      -- A fitted mathematical constant can select a program without supplying a size.
      checkNatural context type.getAppArgs[0]!
    else if ← isProp declaration.type then
      pure ()
    else if declaration.binderInfo.isInstImplicit &&
        (← isLogicalDecisionType declaration.type) then
      -- Equality/decision evidence is logically determined, unlike a native-operation grant.
      pure ()
    else
      throwError "ENTRYPOINT_INDEX: unsupported data binder {declaration.userName}: {type}"
  return context

private def isFixedP256 (owner declaration : Name) : Bool :=
  owner == `QuantumAlg.Algorithms.EllipticCurve.P256 &&
    declaration == `QuantumAlg.EllipticCurve.P256LogicalResources.main

/-- Keep the runtime public-key datum in the specification of the fixed program. -/
private def requireFixedP256Witness (fields : Array (Name × Expr)) : MetaM Unit := do
  let expected := `QuantumAlg.EllipticCurve.P256.DomainParameters.PublicKeyInstance
  requireOwner expected `QuantumAlg.Algorithms.EllipticCurve.P256.DomainParameters
  let witness := administrativeForm (← requireField fields `Witness)
  unless witness.isConstOf expected do
    throwError "ENTRYPOINT_WITNESS: fixed P-256 requires its public-key instance as Witness"

private def finiteCyclicDLPFlavor? (owner declaration : Name) : Option FiniteCyclicDLPFlavor :=
  if owner == `QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Endpoint &&
      declaration == `QuantumAlg.FiniteCyclicDLP.BinaryEndpoint.main then some .binary
  else if owner == `QuantumAlg.Algorithms.FiniteCyclicDLP &&
      declaration == `QuantumAlg.FiniteCyclicDLP.main then some .ordered
  else none

/-- Match the four original binders of the finite-cyclic source contract. -/
def requireDLPTelescope (parameters : Array Expr) (flavor : FiniteCyclicDLPFlavor) :
    MetaM FiniteCyclicDLPParameters := do
  unless parameters.size == 4 do
    throwError "ENTRYPOINT_INDEX: finite-cyclic DLP requires its original four binders"
  let carrier := parameters[0]!
  let group := parameters[1]!
  let finite := parameters[2]!
  let source := parameters[3]!
  let carrierDecl ← carrier.fvarId!.getDecl
  let groupDecl ← group.fvarId!.getDecl
  let finiteDecl ← finite.fvarId!.getDecl
  let sourceDecl ← source.fvarId!.getDecl
  let .sort (.succ _) := administrativeForm carrierDecl.type
    | throwError "ENTRYPOINT_INDEX: finite-cyclic carrier must be a Type"
  unless carrierDecl.binderInfo == .implicit && groupDecl.binderInfo.isInstImplicit &&
      finiteDecl.binderInfo.isInstImplicit && sourceDecl.binderInfo == .default do
    throwError "ENTRYPOINT_INDEX: finite-cyclic binder kinds differ from the source contract"
  requireOwner `Group `Mathlib.Algebra.Group.Defs
  requireOwner `Fintype `Mathlib.Data.Fintype.Defs
  requireOwner `QuantumAlg.FiniteCyclicDLP.KnownOrderProblem `QuantumAlg.Util.FiniteCyclicDLP
  let groupType := administrativeForm groupDecl.type
  let finiteType := administrativeForm finiteDecl.type
  let sourceType := administrativeForm sourceDecl.type
  unless groupType.getAppFn.isConstOf `Group && groupType.getAppArgs == #[carrier] &&
      finiteType.getAppFn.isConstOf `Fintype && finiteType.getAppArgs == #[carrier] &&
      sourceType.getAppFn.isConstOf `QuantumAlg.FiniteCyclicDLP.KnownOrderProblem &&
      sourceType.getAppArgs == #[carrier, group] do
    throwError "ENTRYPOINT_INDEX: DLP requires Group, Fintype and KnownOrderProblem of one carrier"
  return ⟨carrier, group, finite, source, flavor⟩

private def isLogicalResourceECC (owner declaration : Name) : Bool :=
  owner == `QuantumAlg.Algorithms.EllipticCurve.Resources &&
    declaration == `QuantumAlg.EllipticCurve.LogicalResources.main

/-- Only positivity of the requested error is extra evidence for the solution. -/
private def withLogicalResourceBinders {α : Type} (mainType problemType : Expr)
    (visit : Array Expr → Array Expr → Expr → Expr → MetaM α) : MetaM α := do
  checkTelescopeCapabilities mainType
  checkTelescopeCapabilities problemType
  forallTelescope mainType fun parameters result => do
    unless parameters.size == 8 do
      throwError "ENTRYPOINT_BINDERS: fixed-prime ECC requires eight explicit parameters"
    let shared := parameters.extract 0 7
    let mut remaining := problemType
    for parameter in shared do
      let .forallE _ domain body kind := remaining.consumeMData
        | throwError "ENTRYPOINT_BINDERS: incomplete fixed-prime ECC problem telescope"
      let actual ← parameter.fvarId!.getDecl
      unless kind == actual.binderInfo && domain.consumeMData == actual.type.consumeMData do
        throwError "ENTRYPOINT_BINDERS: inconsistent fixed-prime ECC problem parameter"
      remaining := body.instantiate1 parameter
    if remaining.consumeMData.isForall then
      throwError "ENTRYPOINT_BINDERS: excess fixed-prime ECC problem parameter"
    visit parameters shared result remaining

private def requireLogicalResourceLiteral (carrier : Name) (n : Nat) (value : Expr) :
    MetaM Unit := do
  let args := value.getAppArgs
  unless value.isAppOfArity ``OfNat.ofNat 3 && args[0]!.isConstOf carrier &&
      naturalLiteral? args[1]! == some n do
    throwError "ENTRYPOINT_BINDERS: the ECC field and error tests require literal constants"
  checkCanonicalInstance args[2]!

private def logicalResourceLt (carrier : Name) (parameter : Expr) :
    MetaM (Expr × Expr) := do
  let type := (← parameter.fvarId!.getDecl).type.consumeMData
  let args := type.getAppArgs
  unless type.isAppOfArity ``LT.lt 4 && args[0]!.isConstOf carrier do
    throwError "ENTRYPOINT_BINDERS: expected a strict fixed-prime ECC inequality"
  checkCanonicalInstance args[1]!
  return (args[2]!.consumeMData, args[3]!.consumeMData)

/-- The word width bounds the modulus. The separate scalar capacity indexes the borrowed input. -/
private def requireLogicalResourceECCTelescope (parameters : Array Expr) :
    MetaM GrammarContext := do
  let p := parameters[0]!
  let w := parameters[1]!
  let s := parameters[2]!
  let failure := parameters[3]!
  for parameter in parameters do
    unless (← parameter.fvarId!.getDecl).binderInfo.isExplicit do
      throwError "ENTRYPOINT_BINDERS: implicit fixed-prime ECC parameter"
  for n in #[p, w, s] do
    unless (← n.fvarId!.getDecl).type.consumeMData.isConstOf ``Nat do
      throwError "ENTRYPOINT_BINDERS: ECC modulus and capacities must be natural numbers"
  unless (← failure.fvarId!.getDecl).type.consumeMData.isConstOf `Real &&
      (← parameters[4]!.fvarId!.getDecl).type.consumeMData == mkApp (mkConst `Nat.Prime) p do
    throwError "ENTRYPOINT_BINDERS: expected the error target and primality of the fixed modulus"
  let (three, modulus) ← logicalResourceLt ``Nat parameters[5]!
  let (fitted, capacity) ← logicalResourceLt ``Nat parameters[6]!
  let (zero, target) ← logicalResourceLt `Real parameters[7]!
  unless modulus == p && fitted == p && target == failure &&
      capacity.isAppOfArity ``HPow.hPow 6 do
    throwError "ENTRYPOINT_BINDERS: ECC field inequalities or error target mismatch"
  let (two, width) ← homogeneousOperands capacity ``Nat
  unless width == w do
    throwError "ENTRYPOINT_BINDERS: the field capacity must use the field width"
  requireLogicalResourceLiteral ``Nat 3 three
  requireLogicalResourceLiteral ``Nat 2 two.consumeMData
  requireLogicalResourceLiteral `Real 0 zero
  return { naturals := #[p.fvarId!, w.fvarId!, s.fvarId!] }

/-- Resolve only the actual constant being checked to its source name and defining owner. -/
private def requireLogicalResourceHead (name owner : Name) (expression : Expr) : MetaM Unit := do
  let .const actual _ := (administrativeForm expression).getAppFn
    | throwError "ENTRYPOINT_BUDGET: logical ECC expected the named allowance {name}"
  let environment := (← getEnv).setExporting false
  unless (actual == name || actual == mkPrivateNameCore owner name) &&
      environment.contains actual && definingOwner environment actual == owner do
    throwError "ENTRYPOINT_POLICY: logical ECC expected {name} from {owner}"

private def eccPublic := `QuantumAlg.EllipticCurve.LogicalResources
private def eccFixed := eccPublic.str "FixedPrime"
private def eccOwner := `QuantumAlg.Algorithms.EllipticCurve.FixedPrime
private def eccExecution := `QuantumAlg.Algorithms.EllipticCurve.Resources.Execution
private def eccSource :=
  `QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Query.Sparse.Source

private def checkLogicalResourceApplication (name owner : Name) (arguments : Array Expr)
    (expression : Expr) : MetaM Unit := do
  let expression := administrativeForm expression
  requireLogicalResourceHead name owner expression
  unless expression.getAppArgs.map administrativeForm == arguments do
    throwError "ENTRYPOINT_BUDGET: fixed-prime ECC requires the original arguments to {name}"

private def logicalResourceBody (expression : Expr) : MetaM Expr := do
  let some body ← unfoldDefinition? expression (ignoreTransparency := true)
    | throwError "ENTRYPOINT_BUDGET: ECC implementation or formula unavailable"
  return administrativeForm body

private def logicalResourceField (parameters : Array Expr) : Expr :=
  let ctor := mkPrivateNameCore (eccOwner.str "Parameters") (eccFixed ++ `Field.mk)
  mkAppN (mkConst ctor) #[parameters[0]!, parameters[1]!, parameters[4]!, parameters[5]!,
    parameters[6]!]

/-- Check the calibrated algorithm, its fixed-field generator, and the common input and output. -/
private def checkLogicalResourceExecution (parameters : Array Expr)
    (domain problem candidate : Expr) : MetaM Expr := do
  let w := parameters[1]!
  let s := parameters[2]!
  let failure := parameters[3]!
  let count := mkApp (mkConst (eccPublic.str "rounds")) failure
  let indexes := problem.getAppArgs
  unless problem.isAppOfArity problemName 4 && domain.isAppOfArity algorithmName 5 &&
      domain.getAppArgs == indexes.push (mkConst ``Bool.true) do
    throwError "ENTRYPOINT_FORM: the fixed-prime algorithm and problem must share all indices"
  let model := indexes[0]!
  unless model.isAppOfArity `QuantumAlg.ExecutionModel.quantum 4 &&
      model.getAppArgs == #[mkConst `QuantumAlg.AlgorithmGate.model,
        mkConst `QuantumAlg.OracleModel.empty, mkConst `QuantumAlg.BitWord.model,
        mkConst `QuantumAlg.ClassicalOracleModel.empty] do
    throwError "ENTRYPOINT_MODEL: expected the native ECC gates and bit operations without oracles"
  let check := fun name => checkLogicalResourceApplication (eccPublic ++ name) eccExecution
  check `Execution.inputContext #[w, s] indexes[1]!
  check `Execution.outputContext #[w, s, count] indexes[2]!
  let input := `QuantumAlg.ClassicalRoutines.EllipticCurve.Input.Context
  let ctx := `QuantumAlg.Components.Classical.EllipticCurve.Input.Context
  let args := #[mkConst `QuantumAlg.ProblemKind.quantum, w, s]
  checkLogicalResourceApplication (input.str "pre") ctx args (← logicalResourceBody indexes[1]!)
  let empty := mkAppN (mkConst (mkPrivateNameCore ctx (input.str "quantumWires"))) args
  checkLogicalResourceApplication (eccSource.str "sparseRetryOutputContext")
    `QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
    #[indexes[1]!, w, s, empty, count] (← logicalResourceBody indexes[2]!)
  let shape := indexes[3]!
  unless shape.isAppOfArity `QuantumAlg.CShape.option 1 &&
      shape.appArg!.isAppOfArity `QuantumAlg.CShape.unsignedWord 1 &&
      shape.appArg!.appArg!.isAppOfArity ``HAdd.hAdd 6 do
    throwError "ENTRYPOINT_FORM: ECC output must be an optional scalar word"
  let (scalar, offset) ← homogeneousOperands shape.appArg!.appArg! ``Nat
  unless scalar == s do
    throwError "ENTRYPOINT_FORM: ECC result width must use the scalar capacity"
  requireLogicalResourceLiteral ``Nat 4 offset
  check `rounds #[failure] count
  let calibrated ← logicalResourceBody count
  checkLogicalResourceApplication (eccSource.str "window_retry_count")
    `QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Contract
    #[failure] calibrated
  let ceil ← logicalResourceBody calibrated
  unless ceil.isAppOf `Nat.ceil do
    throwError "ENTRYPOINT_CALIBRATION: fixed-prime ECC requires the natural log-ratio ceiling"
  checkPrimitivePrefix ceil 1
  let target := failure.fvarId!
  let ratio ← readReal { precision := #[target] } ceil.appArg!
  unless ratio == .div (.log (.precision target)) (.log (.div (.literal 3) (.literal 4))) do
    throwError "ENTRYPOINT_CALIBRATION: expected log(failure) divided by log(3/4)"
  check `algorithm (parameters.extract 0 7) candidate
  let generated ← logicalResourceBody candidate
  check `algorithmAt ((parameters.extract 0 7).set! 3 count) generated
  let fields ← literalFields algorithmName (← logicalResourceBody generated)
  let field := logicalResourceField parameters
  checkLogicalResourceApplication (eccFixed.str "run") (eccOwner.str "Run") #[field, s, count]
    (← requireField fields `run)
  return count

/-- Walk the literal specification predicates without unfolding arbitrary data definitions. -/
private def logicalResourcePredicate (fields : Array (Name × Expr)) (name : Name)
    (arguments : Nat) : MetaM Expr := do
  let mut body := administrativeForm (← requireField fields name)
  for _ in [:arguments] do
    let .lam _ _ next _ := body
      | throwError "ENTRYPOINT_LITERAL: ECC predicate {name} has the wrong form"
    body := administrativeForm next
  return body

private def checkLogicalResourceCosts (field s count : Expr)
    (costs : Array (Name × Expr)) : MetaM Unit := do
  let args := #[field, s, count]
  let check := fun name part => checkLogicalResourceApplication
    (eccFixed.str name) (eccOwner ++ part) args
  check "events" `Budget (← requireField costs `events)
  check "staticSize" `Size (← requireField costs `codeSize)
  let width := mkApp (mkConst (mkPrivateNameCore (eccOwner.str "Parameters")
    (eccFixed ++ `Field.w))) field
  for (axis, bits) in #[(`resident, "residentBits"), (`auxiliary, "auxiliaryBits")] do
    let storage := administrativeForm (← requireField costs axis)
    requireLogicalResourceHead (eccFixed.str "storage") (eccOwner.str "Budget") storage
    let #[classical, quantum] := storage.getAppArgs
      | throwError "ENTRYPOINT_BUDGET: expected both ECC space allowances"
    checkLogicalResourceApplication (eccFixed.str bits) (eccOwner.str "Classical")
      #[width, s, count] classical
    checkLogicalResourceApplication (eccFixed.str "qubits") (eccOwner.str "Space")
      #[width, count] quantum

/-- Both the field width and scalar capacity index each applicable independent allowance. -/
private def checkLogicalResourceBudget (field s count : Expr)
    (fields : Array (Name × Expr)) : MetaM Unit := do
  let args := #[field, s, count]
  let check := fun name part => checkLogicalResourceApplication
    (eccFixed.str name) (eccOwner ++ part) args
  let budget ← requireField fields `resources
  check "budget" `Budget budget
  check "quantumTime" `Quantum.Hybrid (← requireField fields `quantumTimeLimit)
  let costs ← literalFields `QuantumAlg.ResourceBudget (← logicalResourceBody budget)
  checkLogicalResourceCosts field s count costs

/-- Relate the actual existential witness, state promises and cost record to the same run. -/
private def checkLogicalResourceECC (parameters : Array Expr) (domain problem candidate : Expr)
    (fields : Array (Name × Expr)) : MetaM Unit := do
  let count ← checkLogicalResourceExecution parameters domain problem candidate
  let w := parameters[1]!
  let s := parameters[2]!
  let field := logicalResourceField parameters
  checkLogicalResourceApplication `QuantumAlg.ClassicalRoutines.EllipticCurve.Input.Witness
    `QuantumAlg.Components.Classical.EllipticCurve.Input.Validity #[w, s]
    (← requireField fields `Witness)
  let predicate := logicalResourcePredicate fields
  checkLogicalResourceApplication (eccFixed.str "domain") (eccOwner.str "Run")
    #[field, s, mkBVar 0] (← predicate `valid 2)
  unless (← predicate `initialization 3).isConstOf ``True do
    throwError "ENTRYPOINT_LITERAL: ECC initialization cannot impose extra conditions"
  checkLogicalResourceApplication (eccSource.str "solves_window_input")
    `QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Contract
    #[w, s, mkBVar 1] (← predicate `accepts 3)
  checkLogicalResourceApplication (eccPublic.str "successLowerBound")
    `QuantumAlg.Algorithms.EllipticCurve.DLP.Recovery.Equation #[parameters[3]!]
    (← predicate `successLB 2)
  let promises ← predicate `states 2
  unless promises.isAppOfArity ``List.cons 3 && promises.appArg!.isAppOfArity ``List.nil 1 do
    throwError "ENTRYPOINT_LITERAL: ECC requires the single zero-bank promise"
  checkLogicalResourceApplication (eccFixed.str "zeroRequirement") (eccOwner.str "Caller")
    #[field, s, count] promises.getAppArgs[1]!
  checkLogicalResourceBudget field s count fields

/-- Bind each original ECDLP calibration to its registered definition owner. -/
private def ecdlpFlavor? (owner declaration : Name) : Option ECDLPFlavor :=
  if owner == `QuantumAlg.Algorithms.EllipticCurve.DLP.Endpoint &&
      declaration == `QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.main then
    some .rational
  else if owner == `QuantumAlg.Algorithms.EllipticCurve.DLP.Real &&
      declaration == `QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.RealTarget.main then
    some .real
  else
    none

/-- Check the original mathematical source and either exact public failure telescope. -/
private def requireECDLPTelescope (parameters : Array Expr) (flavor : ECDLPFlavor) :
    MetaM GrammarContext := do
  let rational := flavor == .rational
  unless parameters.size == (if rational then 6 else 5) do
    throwError "ENTRYPOINT_BINDERS: ECDLP requires its original source and failure telescope"
  let modulus := parameters[0]!
  let curve := parameters[1]!
  let source := parameters[2]!
  let fieldCurve := `QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass
  let instanceName := `QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLPInstance
  requireOwner fieldCurve `QuantumAlg.Util.EllipticCurve
  requireOwner instanceName `QuantumAlg.Util.EllipticCurve
  let modulusDecl ← modulus.fvarId!.getDecl
  let curveDecl ← curve.fvarId!.getDecl
  let sourceDecl ← source.fvarId!.getDecl
  let instanceType ← mkAppM instanceName #[curve]
  unless modulusDecl.binderInfo == .implicit && modulusDecl.type.isConstOf ``Nat &&
      curveDecl.binderInfo == .implicit &&
      curveDecl.type.consumeMData == mkApp (mkConst fieldCurve) modulus &&
      sourceDecl.binderInfo.isExplicit && sourceDecl.type.consumeMData == instanceType do
    throwError "ENTRYPOINT_BINDERS: expected one curve and its original ECDLP instance"
  let tolerance := parameters[if rational then 4 else 3]!
  let toleranceDecl ← tolerance.fvarId!.getDecl
  let certificate := parameters.back!
  let certificateDecl ← certificate.fvarId!.getDecl
  unless toleranceDecl.binderInfo.isExplicit && certificateDecl.binderInfo.isExplicit do
    throwError "ENTRYPOINT_BINDERS: the failure target and its certificate must be explicit"
  let expectedCertificate ← if rational then do
      let expansion := parameters[3]!
      let expansionDecl ← expansion.fvarId!.getDecl
      let expansionName := `QuantumAlg.FiniteCyclicDLP.OrderExpansion
      let budgetName := `QuantumAlg.Factoring.FailureBudget
      let wellFormed := `QuantumAlg.Factoring.FailureBudget.WellFormed
      requireOwner expansionName `QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Expansion
      requireOwner budgetName `QuantumAlg.Algorithms.Factoring.Common
      requireOwner wellFormed `QuantumAlg.Algorithms.Factoring.Common
      unless expansionDecl.binderInfo.isExplicit &&
          expansionDecl.type.consumeMData ==
            mkApp (mkConst expansionName) (← ecdlpSubgroupOrder source) &&
          toleranceDecl.type.consumeMData.isConstOf budgetName do
        throwError "ENTRYPOINT_BINDERS: expected the original order expansion and rational budget"
      mkAppM wellFormed #[tolerance]
    else do
      unless toleranceDecl.type.consumeMData.isConstOf `Real do
        throwError "ENTRYPOINT_BINDERS: expected the original real failure target"
      let zero ← mkAppOptM ``OfNat.ofNat #[some (mkConst `Real), some (mkNatLit 0), none]
      mkAppM ``LT.lt #[zero, tolerance]
  unless (← isDefEq certificateDecl.type expectedCertificate) do
    throwError "ENTRYPOINT_BINDERS: failure certificate does not govern the checked tolerance"
  return { naturals := #[modulus.fvarId!], ecdlp := some ⟨source, tolerance, flavor⟩ }

/-- Check compiler visibility and theorem kind for local and imported validation. -/
def requirePublicTheorem (declaration : Name) : MetaM ConstantInfo := do
  let env ← getEnv
  unless isPublicDeclaration env declaration do
    throwError "ENTRYPOINT_VISIBILITY: {declaration} is not exported"
  let info ← getConstInfo declaration
  unless info matches .thmInfo _ do
    throwError "ENTRYPOINT_DECLARATION: {declaration} is not a theorem"
  unless declaration.getString! == "main" do
    throwError "ENTRYPOINT_DECLARATION: final declaration name must be main"
  return info

/-- Candidate origin is diagnostic and imposes no namespace or proof-presentation restriction. -/
def candidateHead? (proof : Expr) (parameters : Array Expr) : Option Name := Id.run do
  let proof := administrativeForm (mkAppN proof parameters)
  unless proof.isAppOfArity ``Exists.intro 4 do return none
  let candidate := administrativeForm proof.getAppArgs[2]!
  match candidate.getAppFn with
  | .const name _ => return some name
  | _ => return none

/-- Validate an executable or listed circuit-family entrypoint and return its marker metadata. -/
def validateOrdinary (declaration : Name) (isFamily : Bool)
    (familyNames precisionNames : Array Name) : MetaM EntryRecord := do
  let mainInfo ← requirePublicTheorem declaration
  let env ← getEnv
  let owner := definingOwner env declaration
  let approvedFamily := circuitFamilies.contains (owner, declaration)
  unless isFamily == approvedFamily do
    throwError "ENTRYPOINT_KIND: category differs from the fixed circuitFamilies policy"
  unless isFamily || familyNames.isEmpty do
    throwError "ENTRYPOINT_ROLE: executable entries cannot declare family data"
  let specification := declaration.getPrefix.str "problem"
  unless definingOwner env specification == owner && isPublicDeclaration env specification do
    throwError "ENTRYPOINT_OWNER: problem and main must be public in the same defining module"
  let .defnInfo problemInfo ← getConstInfo specification
    | throwError "ENTRYPOINT_LITERAL: namespace-local problem must be a definition"
  unless mainInfo.levelParams.length == problemInfo.levelParams.length do
    throwError "ENTRYPOINT_BINDERS: universe parameter counts differ"
  let levels ← mainInfo.levelParams.mapM fun _ => mkFreshLevelMVar
  let mainType := mainInfo.type.instantiateLevelParams mainInfo.levelParams levels
  let problemType := problemInfo.type.instantiateLevelParams problemInfo.levelParams levels
  let problemValue := problemInfo.value.instantiateLevelParams problemInfo.levelParams levels
  let readProof := isLogicalResourceECC owner declaration
  let proof := (mainInfo.value? (allowOpaque := readProof)).getD (mkConst declaration levels)
  let proof := proof.instantiateLevelParams mainInfo.levelParams levels
  let signedOrderFinding := isSignedOrderFinding owner declaration
  let retainedSampler := isRetainedSampler owner declaration
  let binders := if retainedSampler then
      withRetainedSamplerBinders mainType problemType
    else if isNativeExponentiation owner declaration then
      withExponentiationBinders declaration mainType problemType
    else if isControlledPointAddition owner declaration then
      withControlledPointAdditionBinders mainType problemType
    else if isLogicalResourceECC owner declaration then
      withLogicalResourceBinders mainType problemType
    else withOrderFindingBinders signedOrderFinding mainType problemType
  binders fun parameters problemParameters result problemResult => do
    let family ← resolveRoles parameters familyNames
    let precision ← resolveRoles parameters precisionNames
    let context : GrammarContext ←
      if retainedSampler then do
        unless family.isEmpty && precision.isEmpty do
          throwError "ENTRYPOINT_ROLE: the retained sampler has no family or precision roles"
        let sampler ← requireRetainedSamplerTelescope parameters
        pure { naturals := #[sampler.modulus.fvarId!], retainedSampler := some sampler }
      else if signedOrderFinding then do
        unless family.isEmpty && precision.isEmpty && parameters.size == 3 do
          throwError "ENTRYPOINT_BINDERS: expected signed order-finding parameters"
        let signedBase ← parameters[1]!.fvarId!.getDecl
        unless signedBase.binderInfo.isExplicit && (← whnfR signedBase.type).isConstOf ``Int do
          throwError "ENTRYPOINT_BINDERS: order finding expects the original signed base"
        classifyBinders #[parameters[0]!, parameters[2]!] #[] #[]
      else if isCapacityOrderFinding owner declaration then do
        unless family.isEmpty && precision.isEmpty && parameters.size == 4 do
          throwError "ENTRYPOINT_BINDERS: expected capacity-indexed order-finding parameters"
        requireModulusCertificate parameters[0]! parameters[1]!
        classifyBinders #[parameters[0]!, parameters[2]!, parameters[3]!] #[] #[]
      else if isClassicalOrderRecovery owner declaration then do
        unless family.isEmpty && precision.isEmpty && parameters.size == 3 do
          throwError
            "ENTRYPOINT_BINDERS: expected width, phase bits and the original fitted modulus"
        requireModulusCertificate parameters[0]! parameters[2]!
        classifyBinders (parameters.extract 0 2) #[] #[]
      else if isNativeExponentiation owner declaration then do
        unless family.isEmpty && precision.isEmpty do
          throwError "ENTRYPOINT_ROLE: exponentiation uses no family or precision roles"
        classifyBinders (parameters.extract 0 2) #[] #[]
      else if isControlledPointAddition owner declaration then do
        unless family.isEmpty && precision.isEmpty do
          throwError "ENTRYPOINT_ROLE: controlled point addition uses no family or precision roles"
        pure { pointAddition := some parameters[0]!.fvarId! }
      else if isFixedP256 owner declaration then do
        unless family.isEmpty && precision.isEmpty do
          throwError "ENTRYPOINT_ROLE: fixed P-256 has no family or precision parameters"
        unless parameters.isEmpty do
          throwError "ENTRYPOINT_BINDERS: fixed P-256 takes no program parameters"
        pure {}
      else if isLogicalResourceECC owner declaration then do
        unless family.isEmpty && precision.map (·.position) == #[3] do
          throwError "ENTRYPOINT_ROLE: logical ECC requires its real failure target at position 3"
        requireLogicalResourceECCTelescope parameters
      else if let some flavor := ecdlpFlavor? owner declaration then do
        let expected : Array Nat := if flavor == .rational then #[] else #[3]
        unless family.isEmpty && precision.map (·.position) == expected do
          throwError "ENTRYPOINT_ROLE: ECDLP precision must match its original failure target"
        requireECDLPTelescope parameters flavor
      else if let some flavor := finiteCyclicDLPFlavor? owner declaration then do
        unless family.isEmpty && precision.isEmpty do
          throwError "ENTRYPOINT_ROLE: finite-cyclic DLP uses no family or precision roles"
        pure { finiteCyclicDLP := some (← requireDLPTelescope parameters flavor) }
      else if owner == `QuantumAlg.Primitives.QFT.Semiclassical.Endpoint &&
          declaration == `QuantumAlg.QuantumFourierTransform.Semiclassical.main then do
        unless family.isEmpty && precision.isEmpty && parameters.size == 2 do
          throwError "ENTRYPOINT_BINDERS: expected semiclassical direction and width"
        let direction ← parameters[0]!.fvarId!.getDecl
        unless direction.binderInfo.isExplicit && (← whnfR direction.type).isConstOf ``Bool do
          throwError "ENTRYPOINT_BINDERS: semiclassical direction must be an explicit Bool"
        -- The direction fixes the phase sign and supplies no budget or model dimension.
        classifyBinders (parameters.extract 1 2) #[] #[]
      else if owner == `QuantumAlg.Primitives.QSP.SingleQubit.Chebyshev.Execution &&
          declaration == `QuantumAlg.ReflectionBasedQuantumSignalProcessing.Execution.main then do
        unless parameters.size == 4 && family.map (·.position) == #[0, 1, 2] &&
            precision.isEmpty do
          throwError "ENTRYPOINT_BINDERS: expected the original phases, signal and interval proof"
        let phases := parameters[1]!
        let realSequence := mkApp (mkConst ``List [.zero]) (mkConst `Real)
        unless ← isDefEq (← inferType phases) realSequence do
          throwError "ENTRYPOINT_BINDERS: expected a list of real phases"
        let checked ← classifyBinders parameters family precision
        pure { checked with qspPhaseList := some phases.fvarId! }
      else if owner == `QuantumAlg.Primitives.MAU.Multiplication.Gidney.Endpoint.Contract &&
          declaration == `QuantumAlg.MAU.Multiplication.Gidney.main then do
        unless parameters.size == 4 && family.isEmpty && precision.isEmpty do
          throwError "ENTRYPOINT_BINDERS: expected original fitted modulus and unit coefficient"
        let modulus ← mkAppM ``Fin.val #[parameters[1]!]
        let ring ← mkAppM `ZMod #[modulus]
        let units ← mkAppOptM `Units #[some ring, none]
        let coefficientType ← inferType parameters[3]!
        unless ← withTransparency .all (isDefEq coefficientType units) do
          throwError
            m!"ENTRYPOINT_BINDERS: fitted residue unit expected: {units}, got {coefficientType}"
        classifyBinders (parameters.extract 0 3) #[] #[]
      else
        classifyBinders parameters family precision
    let domain ← checkOrdinaryShape declaration problemParameters result
    unless (← whnfR problemResult).isAppOfArity problemName 4 do
      throwError "ENTRYPOINT_FORM: problem has the wrong Core result type"
    let executionModel := domain.getAppArgs[0]!
    checkModel context `QuantumAlg.ExecutionModel executionModel
    let literal := administrativeForm (mkAppN problemValue problemParameters)
    rejectProblemProjection literal
    let fields ← literalFields problemName literal
    if isFixedP256 owner declaration then
      requireFixedP256Witness fields
    if isLogicalResourceECC owner declaration then
      let body := administrativeForm (mkAppN proof parameters)
      unless body.isAppOfArity ``Exists.intro 4 do
        throwError "ENTRYPOINT_CANDIDATE: fixed-prime ECC must exhibit its generated algorithm"
      let candidate := administrativeForm body.getAppArgs[2]!
      checkLogicalResourceECC parameters domain problemResult candidate fields
    else
      checkBudgetFields { context with executionModel := some executionModel } fields
    return {
      owner := owner
      declaration := declaration
      problem := some specification
      kind := if isFamily then .circuitFamily else .executable
      family := family
      precision := precision
      candidateHead := candidateHead? proof parameters }

/-- Results listed in `conditionalResults` require a nonempty explanation. -/
def validateExempt (declaration : Name) (reason : String) : MetaM EntryRecord := do
  let info ← requirePublicTheorem declaration
  let owner := definingOwner (← getEnv) declaration
  unless conditionalResults.contains (owner, declaration) do
    throwError "ENTRYPOINT_EXEMPT: {declaration} is not an approved conditional result"
  if reason.trimAscii.toString.isEmpty then
    throwError "ENTRYPOINT_EXEMPT: a concrete nonempty reason is required"
  let shape ← forallTelescopeReducing info.type fun _ result => endpointShape result
  if shape == .other || shape == .algorithmExists then
    throwError "ENTRYPOINT_EXEMPT: approved result no longer has an executable-shaped conclusion"
  return {
    owner := owner
    declaration := declaration
    problem := none
    kind := .theoremResult
    exemptReason := some reason }

/-- Recheck actual signatures and policies when consuming imported metadata. -/
def revalidateRecord (record : EntryRecord) : MetaM Unit := do
  unless definingOwner (← getEnv) record.declaration == record.owner do
    throwError "ENTRYPOINT_CENSUS: defining module differs for {record.declaration}"
  let checked ← match record.kind with
    | .theoremResult =>
        let some reason := record.exemptReason
          | throwError "ENTRYPOINT_CENSUS: conditional result has no reason"
        validateExempt record.declaration reason
    | .executable | .circuitFamily =>
        if record.exemptReason.isSome then
          throwError "ENTRYPOINT_CENSUS: ordinary entry has an exemption reason"
        validateOrdinary record.declaration (record.kind == .circuitFamily)
          (record.family.map (·.userName)) (record.precision.map (·.userName))
  let actual := if isLogicalResourceECC record.owner record.declaration then checked
    else { checked with candidateHead := record.candidateHead }
  unless actual == record do
    throwError "ENTRYPOINT_CENSUS: persisted record differs from actual validation"

/-- Enumerate only the requested owner's declarations. The local part of the checked
environment and each imported module's complete name table use Lean's own partition.
Resolve each imported name in the full environment to preserve the defining module
and declaration kind when several imports contribute the same constant. -/
private def forPublicDeclarations (env : Environment) (owner : Name)
    (visit : Name → ConstantInfo → MetaM Unit) : MetaM Unit := do
  if env.mainModule == owner then
    for (name, info) in env.constants.map₂.toList do
      if definingOwner env name == owner && isPublicDeclaration env name then
        visit name info
  if let some index := env.getModuleIdx? owner then
    for name in env.header.moduleData[index]!.constNames do
      if definingOwner env name == owner && isPublicDeclaration env name then
        let some info := env.find? name
          | throwError "ENTRYPOINT_CENSUS: missing imported declaration {name}"
        visit name info

/-- Require an ordinary marked module's public declarations to be exactly its `problem`/`main`
pair, using compiler-reported defining modules and visibility. -/
def checkOwnerSurface (owner : Name)
    (records : Array EntryRecord) : MetaM Unit := withoutExporting do
  requireFullOwnerData #[owner]
  let ordinary := records.filter (fun record =>
    record.owner == owner && record.kind != .theoremResult)
  if ordinary.isEmpty then return
  unless ordinary.size == 1 do
    throwError "ENTRYPOINT_SURFACE: an executable module must have exactly one problem/main pair"
  let record := ordinary[0]!
  let some specification := record.problem
    | throwError "ENTRYPOINT_SURFACE: ordinary record has no problem"
  let env ← getEnv
  forPublicDeclarations env owner fun name _ => do
    unless name == record.declaration || name == specification do
      throwError "ENTRYPOINT_SURFACE: extra public declaration {name}"

/-- Inspect public declarations in the specified defining modules and reject executable-shaped
results without a checked marker, independently of any supplied declaration-expectation list. -/
def checkPublicCensus (owners : Array Name)
    (records : Array EntryRecord) : MetaM Unit := withoutExporting do
  requireFullOwnerData owners
  let env ← getEnv
  for owner in owners do
    forPublicDeclarations env owner fun name info => do
      let shape ← forallTelescopeReducing info.type fun _ result => endpointShape result
      let isMain := name.getString! == "main"
      if shape == .existential ||
          (isMain && (shape == .directSolves || shape == .algorithmExists)) then
        unless info matches .thmInfo _ do
          throwError "ENTRYPOINT_DECLARATION: executable result {name} must be a theorem"
        unless (records.filter (·.declaration == name)).size == 1 do
          throwError "ENTRYPOINT_UNTAGGED: executable-shaped public result {name}"

end QuantumAlg.Entrypoint
end
