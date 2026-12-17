/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

public import QuantumAlg.Util.Entrypoint.Policy

/-!
# Typed independent-budget grammar

The grammar inspects typed syntax before delta reduction and validates
canonical arithmetic instances. Precision variables may occur only in the
amplitude-scale and logarithmic retry expressions recognized by `isCalibration`.
Execution-model normalization is defined in `QuantumAlg.Util.Entrypoint.Models`.
-/

open Lean Meta

public meta section
namespace QuantumAlg.Entrypoint

/-- The two registered finite-cyclic programs have distinct native grants. -/
inductive FiniteCyclicDLPFlavor where
  | binary
  | ordered
  deriving BEq

/-- The compiler locals of a registered finite-cyclic DLP's mathematical input. -/
structure FiniteCyclicDLPParameters where
  /-- The abstract ambient group carrier. -/
  carrier : Expr
  /-- Its actual group instance. -/
  group : Expr
  /-- Its actual finiteness instance. -/
  finite : Expr
  /-- The source witness with the public known order. -/
  source : Expr
  /-- The exact registered owner determines the native grant vocabulary. -/
  flavor : FiniteCyclicDLPFlavor

/-- The original retained sampler accepts a native word grant and one live context. -/
structure RetainedSamplerParameters where
  /-- The actual ambient execution model. -/
  model : Expr
  /-- Evidence that the selected native word operation model is exactly BitWord.model. -/
  selected : Expr
  /-- The original structural caller context. -/
  caller : Expr
  /-- The original modulus index. -/
  modulus : Expr

/-- The two original ECDLP contracts have different public failure targets. -/
inductive ECDLPFlavor where
  | rational
  | real
  deriving BEq

/-- The exact source and calibration in the registered opaque-query ECDLP telescope. -/
structure ECDLPParameters where
  /-- The original publicly specified elliptic-curve instance. -/
  source : Expr
  /-- The original rational failure budget or positive real failure target. -/
  tolerance : Expr
  /-- The owner determines which original calibration is available. -/
  flavor : ECDLPFlavor

/-- Only explicitly classified index variables may occur in budget expressions. -/
structure GrammarContext where
  /-- Natural-valued scale variables admitted in independent budgets. -/
  naturals : Array FVarId := #[]
  /-- Positive scale variables admitted through their natural coercions. -/
  positives : Array FVarId := #[]
  /-- Real precision variables that may occur in the supported calibration expressions. -/
  precision : Array FVarId := #[]
  /-- Mathematical-family variables that may be arguments of the listed family statistics. -/
  family : Array FVarId := #[]
  /-- Local finite indices introduced while checking bounded sums. -/
  bounded : Array FVarId := #[]
  /-- The already validated execution model whose kind may index resource coordinates. -/
  executionModel : Option Expr := none
  /-- The exact registered DLP mathematical telescope, when present. -/
  finiteCyclicDLP : Option FiniteCyclicDLPParameters := none
  /-- The original list of real phases in the reviewed Chebyshev execution signature. -/
  qspPhaseList : Option FVarId := none
  /-- The original fixed arithmetic parameters of controlled affine point addition. -/
  pointAddition : Option FVarId := none
  /-- The exact registered retained sampler's reviewed telescope, when present. -/
  retainedSampler : Option RetainedSamplerParameters := none
  /-- The exact registered ECDLP source and calibration, when present. -/
  ecdlp : Option ECDLPParameters := none

/-- The exact original subgroup order projection of the checked ECDLP instance. -/
def ecdlpSubgroupOrder (source : Expr) : MetaM Expr := do
  let projection := `QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLPInstance.subgroupOrder
  requireOwner projection `QuantumAlg.Util.EllipticCurve
  mkAppM projection #[source]

/-- Fixed namespace shared by the source-dependent ECDLP model and its budget checks. -/
def ecdlpQueryNamespace : Name :=
  `QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Canonical.QueryModel

/-- Only the original order and repeat calibration can supply extra natural indices. -/
private def checkECDLPNatural (context : GrammarContext) (expression : Expr) : MetaM Bool := do
  let some parameters := context.ecdlp | return false
  let .const declaration _ := expression.getAppFn | return false
  let order :=
    `QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLPInstance.subgroupOrder
  if declaration == order then
    unless expression == (← ecdlpSubgroupOrder parameters.source) do
      throwError "ENTRYPOINT_BUDGET: subgroup order must use the checked ECDLP source"
    return true
  let (calibration, owner) := match parameters.flavor with
    | .rational =>
        ( `QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Canonical.retryCountForBudget,
          `QuantumAlg.Algorithms.EllipticCurve.DLP.Probability.Model)
    | .real =>
        ( (ecdlpQueryNamespace ++ `Recovery.realRepetitionCount),
          `QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Real.Calibration)
  unless declaration == calibration do return false
  requireOwner declaration owner
  unless expression == (← mkAppM calibration #[parameters.source, parameters.tolerance]) do
    throwError "ENTRYPOINT_BUDGET: ECDLP calibration requires the original source and target"
  return true

/-- Ordinary group action is the sole coordinate of the original opaque ECDLP oracle. -/
private def isECDLPQueryCoordinate (context : GrammarContext) (declaration owner : Name) : Bool :=
  context.ecdlp.isSome &&
    owner == `QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Model &&
    declaration ==
      (ecdlpQueryNamespace ++ `Coordinate.groupAction)

private def pointParameterType : Name :=
  `QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.VariableModularMul.Parameters

private def isPointParameterField (parameter : FVarId) (field : Name) (index : Nat)
    (expression : Expr) : Bool :=
  let expression := administrativeForm expression
  if expression.isAppOfArity field 1 then
    expression.getAppArgs[0]! == .fvar parameter
  else
    match expression with
    | .proj name projection receiver =>
        name == pointParameterType && projection == index && receiver == .fvar parameter
    | _ => false

/-- Only the fitted width and the modulus of the checked arithmetic input affect these budgets. -/
private def checkPointAdditionNatural (context : GrammarContext) (expression : Expr) :
    MetaM Bool := do
  let some parameter := context.pointAddition | return false
  let owner := `QuantumAlg.Primitives.EllipticCurve.Arithmetic.VariableModularMultiplication
  let width := pointParameterType.str "width"
  let modulus := pointParameterType.str "modulus"
  if isPointParameterField parameter width 0 expression then
    requireOwner width owner
    return true
  unless expression.isAppOfArity `ZMod.val 2 &&
      isPointParameterField parameter modulus 2 expression.getAppArgs[1]! do return false
  requireOwner modulus owner
  requireOwner `ZMod.val `Mathlib.Data.ZMod.Basic
  return true

/-- Require the original source and its group instance at a reviewed mathematical operation. -/
def requireDLPSource (parameters : FiniteCyclicDLPParameters) (expression : Expr)
    (declaration owner : Name) : MetaM Unit := do
  let expression := administrativeForm expression
  requireOwner declaration owner
  unless expression.getAppFn.isConstOf declaration &&
      expression.getAppArgs == #[parameters.carrier, parameters.group, parameters.source] do
    throwError "ENTRYPOINT_BUDGET: finite-cyclic bound must use the checked source instance"

/-- Accept the compiler projection form of the same source-order field. -/
def requireDLPOrder (parameters : FiniteCyclicDLPParameters) (expression : Expr) : MetaM Unit := do
  let declaration := `QuantumAlg.FiniteCyclicDLP.KnownOrderProblem.order
  let owner := `QuantumAlg.Util.FiniteCyclicDLP
  let expression := administrativeForm expression
  if let .proj structureName index source := expression then
    requireOwner declaration owner
    let some projection := (← getEnv).getProjectionFnInfo? declaration
      | throwError "ENTRYPOINT_POLICY: missing finite-cyclic source order projection"
    unless structureName == `QuantumAlg.FiniteCyclicDLP.KnownOrderProblem &&
        projection.i == index && source == parameters.source do
      throwError "ENTRYPOINT_BUDGET: finite-cyclic bound must use the checked source order"
  else
    requireDLPSource parameters expression declaration owner

/-- Inspect the exact ambient carrier, group and finiteness arguments of a declared grant. -/
def hasDLPGroupArguments (parameters : FiniteCyclicDLPParameters) (expression : Expr) : Bool :=
  (administrativeForm expression).getAppArgs ==
    #[parameters.carrier, parameters.group, parameters.finite]

/-- The native query geometry is the width-only projection of the same source instance. -/
def requireDLPGeometry (parameters : FiniteCyclicDLPParameters)
    (expression : Expr) : MetaM Unit :=
  requireDLPSource parameters expression
    `QuantumAlg.FiniteCyclicDLP.Binary.Runtime.Geometry.ofProblem
    `QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Geometry

/-- The exact positive cardinality of the carrier of the declared finite-group service. -/
def checkDLPCardinality (context : GrammarContext) (expression : Expr) : MetaM Bool := do
  let some parameters := context.finiteCyclicDLP | return false
  let expression := administrativeForm expression
  let declaration := `QuantumAlg.ClassicalFiniteGroupOracle.cardinality
  unless expression.getAppFn.isConstOf declaration do return false
  requireOwner declaration `QuantumAlg.Components.Classical.Oracle.FiniteGroup
  unless hasDLPGroupArguments parameters expression do
    throwError "ENTRYPOINT_BUDGET: finite-cyclic cardinality must use the checked group"
  return true

/-- These source-size atoms have no circuit, path, operation grant or group-element input. -/
def checkDLPSizeAtom (context : GrammarContext) (expression : Expr) : MetaM Bool := do
  let some parameters := context.finiteCyclicDLP | return false
  let expression := administrativeForm expression
  let geometryOwner := `QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Geometry
  if let .proj structureName index inner := expression then
    if structureName == `QuantumAlg.FiniteCyclicDLP.KnownOrderProblem then
      requireDLPOrder parameters expression
      return true
    unless structureName == `QuantumAlg.FiniteCyclicDLP.Binary.Runtime.Geometry &&
        index < 2 do return false
    requireOwner structureName geometryOwner
    requireDLPGeometry parameters inner
    return true
  let .const declaration _ := expression.getAppFn | return false
  let arguments := expression.getAppArgs
  let sourceAtoms := #[
    (`QuantumAlg.FiniteCyclicDLP.KnownOrderProblem.order, `QuantumAlg.Util.FiniteCyclicDLP),
    (`QuantumAlg.FiniteCyclicDLP.Binary.groupWidth,
      `QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Encoding),
    (`QuantumAlg.FiniteCyclicDLP.OrderPreparation.width,
      `QuantumAlg.Primitives.FiniteCyclicDLP.Order.Preparation),
    (`QuantumAlg.FiniteCyclicDLP.Binary.sampleCount,
      `QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Amplification)]
  if let some (_, owner) := sourceAtoms.find? (fun entry => entry.1 == declaration) then
    requireDLPSource parameters expression declaration owner
    return true
  if declaration == `QuantumAlg.FiniteCyclicDLP.BinaryEndpoint.quantumTimeLimit then
    requireOwner declaration `QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Endpoint.Specification
    unless arguments == #[parameters.carrier, parameters.group, parameters.finite,
        parameters.source] do
      throwError "ENTRYPOINT_BUDGET: finite-cyclic time bound must use the checked source instance"
    return true
  if declaration == `Fintype.card then
    requireOwner declaration `Mathlib.Data.Fintype.Card
    unless arguments == #[parameters.carrier, parameters.finite] do
      throwError "ENTRYPOINT_BUDGET: finite-cyclic cardinality must use the checked group"
    return true
  if declaration == `QuantumAlg.FiniteCyclicDLP.Binary.Runtime.Geometry.orderWidth ||
      declaration == `QuantumAlg.FiniteCyclicDLP.Binary.Runtime.Geometry.phaseWidth then
    requireOwner declaration geometryOwner
    unless arguments.size == 1 do
      throwError "ENTRYPOINT_BUDGET: malformed finite-cyclic width projection"
    requireDLPGeometry parameters arguments[0]!
    return true
  let countHeads := #[
    `QuantumAlg.FiniteCyclicDLP.OrderPreparation.cnotCount,
    `QuantumAlg.FiniteCyclicDLP.OrderPreparation.singleQubitCount,
    `QuantumAlg.FiniteCyclicDLP.OrderPreparation.unitDepth]
  unless countHeads.contains declaration do return false
  requireOwner declaration `QuantumAlg.Primitives.FiniteCyclicDLP.Order.Preparation
  unless arguments.size == 2 do
    throwError "ENTRYPOINT_BUDGET: malformed finite-cyclic preparation count"
  requireDLPOrder parameters arguments[0]!
  requireDLPSource parameters arguments[1]!
    `QuantumAlg.FiniteCyclicDLP.OrderExecution.canonicalExpansion
    `QuantumAlg.Primitives.FiniteCyclicDLP.Order.Execution
  return true

/-- Coordinate constructors of the two fixed native DLP query grants. -/
def isDLPQueryCoordinate (context : GrammarContext) (declaration owner : Name) : Bool :=
  context.finiteCyclicDLP.isSome &&
    ((owner == `QuantumAlg.Primitives.FiniteCyclicDLP.Order.Oracle &&
      declaration == `QuantumAlg.FiniteCyclicDLP.OrderOracle.Coordinate.ux) ||
    (owner == `QuantumAlg.Components.Classical.Oracle.FiniteGroup && #[
      `QuantumAlg.ClassicalFiniteGroupOracle.Coordinate.reset,
      `QuantumAlg.ClassicalFiniteGroupOracle.Coordinate.groupOperation,
      `QuantumAlg.ClassicalFiniteGroupOracle.Coordinate.equalityTest].contains declaration))

/-- A checked real expression is retained as syntax for calibration-shape checking. -/
inductive RealTerm where
  | literal (value : Nat)
  | precision (id : FVarId)
  | family (id : FVarId)
  | natural (expression : Expr)
  | circleConstant
  | add (left right : RealTerm)
  | sub (left right : RealTerm)
  | mul (left right : RealTerm)
  | div (left right : RealTerm)
  | inv (body : RealTerm)
  | neg (body : RealTerm)
  | log (body : RealTerm)
  | logb (base body : RealTerm)
  | pow (base : RealTerm) (exponent : Expr)
  deriving Inhabited, BEq

/-- Width and mathematical bounds are checked by their actual inferred types. -/
def requireType (expression : Expr) (typeName : Name) : MetaM Unit := do
  unless ← isDefEq (← inferType expression) (mkConst typeName) do
    throwError "ENTRYPOINT_BUDGET: expected {typeName}"

/-- Prefix parameters of a fixed primitive are types, proofs or canonical instances. -/
def checkPrimitivePrefix (expression : Expr) (dataCount : Nat) : MetaM Unit := do
  let arguments := expression.getAppArgs
  unless dataCount ≤ arguments.size do
    throwError "ENTRYPOINT_BUDGET: malformed primitive application"
  for index in [:arguments.size - dataCount] do
    let argument := arguments[index]!
    let type ← inferType argument
    unless type.isSort || (← isProof argument) do
      checkCanonicalInstance argument

/-- Require arithmetic primitive heads to originate in Lean or Mathlib dependency modules. -/
def checkArithmeticHead (expression : Expr) : MetaM Unit := do
  let .const declaration _ := expression.getAppFn
    | throwError "ENTRYPOINT_BUDGET: expected a primitive head"
  unless isArithmeticOwner (definingOwner (← getEnv) declaration) do
    throwError "ENTRYPOINT_BUDGET: arithmetic primitive must be defined in Init or Mathlib"

/-- Numeric operations cannot change their carrier by a custom notation instance. -/
def homogeneousOperands (expression : Expr) (carrier : Name) : MetaM (Expr × Expr) := do
  let arguments := expression.getAppArgs
  unless arguments.size == 6 do
    throwError "ENTRYPOINT_BUDGET: malformed overloaded binary operation"
  for position in [:3] do
    unless ← isDefEq arguments[position]! (mkConst carrier) do
      throwError "ENTRYPOINT_BUDGET: wrong numeric carrier"
  checkCanonicalInstance arguments[3]!
  return (arguments[4]!, arguments[5]!)

private def orderedCalibrationError {α : Type} : MetaM α :=
  throwError "ENTRYPOINT_CALIBRATION: expected the original full-order DLP retry formula"

private def requireCalibrationLiteral (type : Name) (value : Nat) (expression : Expr) :
    MetaM Unit := do
  let expression := administrativeForm expression
  requireType expression type
  if naturalLiteral? expression == some value then return
  unless expression.isAppOfArity ``OfNat.ofNat 3 do orderedCalibrationError
  let arguments := expression.getAppArgs
  unless naturalLiteral? arguments[1]! == some value do orderedCalibrationError
  checkCanonicalInstance arguments[2]!

private def orderedNatOperands (primitive overload : Name) (expression : Expr) :
    MetaM (Expr × Expr) := do
  let expression := administrativeForm expression
  if expression.isAppOfArity primitive 2 then
    checkArithmeticHead expression
    let arguments := expression.getAppArgs
    return (arguments[0]!, arguments[1]!)
  unless expression.isAppOfArity overload 6 do orderedCalibrationError
  homogeneousOperands expression ``Nat

private def orderedRealDivision (expression : Expr) : MetaM (Expr × Expr) := do
  let expression := administrativeForm expression
  unless expression.isAppOfArity ``HDiv.hDiv 6 do orderedCalibrationError
  homogeneousOperands expression `Real

private def orderedLogArgument (expression : Expr) : MetaM Expr := do
  let expression := administrativeForm expression
  unless expression.isAppOfArity `Real.log 1 do orderedCalibrationError
  checkArithmeticHead expression
  return expression.getAppArgs[0]!

private def orderedNatCastArgument (expression : Expr) : MetaM Expr := do
  let expression := administrativeForm expression
  requireType expression `Real
  unless expression.isAppOfArity `Nat.cast 3 || expression.isAppOfArity `NatCast.natCast 3 do
    orderedCalibrationError
  let arguments := expression.getAppArgs
  checkCanonicalInstance arguments[1]!
  return administrativeForm arguments[2]!

private def checkOrderedDLPDenominator (parameters : FiniteCyclicDLPParameters)
    (denominator : Expr) : MetaM Unit := do
  let (four, squared) ← orderedNatOperands ``Nat.mul ``HMul.hMul denominator
  requireCalibrationLiteral ``Nat 4 four
  let (exponential, factor) ← orderedNatOperands ``Nat.pow ``HPow.hPow squared
  requireCalibrationLiteral ``Nat 2 factor
  let (two, width) ← orderedNatOperands ``Nat.pow ``HPow.hPow exponential
  requireCalibrationLiteral ``Nat 2 two
  let width := administrativeForm width
  unless width.isAppOfArity `Nat.clog 2 do orderedCalibrationError
  checkArithmeticHead width
  requireCalibrationLiteral ``Nat 2 width.getAppArgs[0]!
  let (twelve, order) ← orderedNatOperands ``Nat.mul ``HMul.hMul width.getAppArgs[1]!
  requireCalibrationLiteral ``Nat 12 twelve
  requireDLPOrder parameters order

private def checkOrderedDLPCeil (parameters : FiniteCyclicDLPParameters) (ceil : Expr) :
    MetaM Unit := do
  checkArithmeticHead ceil
  checkPrimitivePrefix ceil 1
  let arguments := ceil.getAppArgs
  let (numerator, failure) ← orderedRealDivision arguments[arguments.size - 1]!
  requireCalibrationLiteral `Real 3 (← orderedLogArgument numerator)
  let (denominator, complement) ← orderedRealDivision (← orderedLogArgument failure)
  let denominator ← orderedNatCastArgument denominator
  let (same, totient) ← orderedNatOperands ``Nat.sub ``HSub.hSub
    (← orderedNatCastArgument complement)
  unless denominator == administrativeForm same do orderedCalibrationError
  checkOrderedDLPDenominator parameters denominator
  let totient := administrativeForm totient
  unless totient.isAppOfArity `Nat.totient 1 do orderedCalibrationError
  requireOwner `Nat.totient `Mathlib.Data.Nat.Totient
  requireDLPOrder parameters totient.getAppArgs[0]!

/-- The full-order calibration is the original exact formula on the caller's source order. -/
private def checkOrderedDLPRepeat (context : GrammarContext) (expression : Expr) :
    MetaM Bool := do
  let some parameters := context.finiteCyclicDLP | return false
  unless parameters.flavor == .ordered do return false
  let expression := administrativeForm expression
  let arguments := expression.getAppArgs
  let primitive := expression.isAppOfArity ``Nat.max 2
  let overloaded := expression.isAppOfArity ``Max.max 4
  unless primitive || overloaded do return false
  let ceil := administrativeForm arguments[arguments.size - 1]!
  unless ceil.isAppOf `Nat.ceil do return false
  if primitive then
    checkArithmeticHead expression
  else
    requireType expression ``Nat
    checkCanonicalInstance arguments[1]!
  requireCalibrationLiteral ``Nat 1 arguments[arguments.size - 2]!
  checkOrderedDLPCeil parameters ceil
  return true

/-- Recognize a single precision-variable node in the typed real-expression grammar. -/
def isPrecisionAtom : RealTerm → Bool
  | .precision _ => true
  | _ => false

/-- Recognize the two literal reciprocal forms of one precision variable. -/
def isOneOver : RealTerm → Bool
  | .inv (.precision _) | .div (.literal 1) (.precision _) => true
  | _ => false

/-- AE's two retained explicit spellings of pi/(eps*eta). -/
def isAmplitudeScale : RealTerm → Bool
  | .div .circleConstant (.mul left right) => isPrecisionAtom left && isPrecisionAtom right
  | .div left (.div right .circleConstant) => isOneOver left && isPrecisionAtom right
  | _ => false

/-- Recognize the retained precision numerator forms for retry calibration. -/
def isRetryNumerator : RealTerm → Bool
  | .precision _ | .div (.precision _) (.literal 2) => true
  | _ => false

/-- Recognize `147/256`, `3/4` and `1 - 1/(48*n)`, allowing either order of the last product. -/
def isRetryFailure : RealTerm → Bool
  | .div (.literal 147) (.literal 256) => true
  | .div (.literal 3) (.literal 4) => true
  | .sub (.literal 1) (.div (.literal 1) (.mul (.literal 48) (.natural _))) => true
  | .sub (.literal 1) (.div (.literal 1) (.mul (.natural _) (.literal 48))) => true
  | _ => false

/-- Recognize amplitude-scale expressions and logarithmic ratios for the listed retry failures. -/
def isCalibration : RealTerm → Bool
  | .div (.log numerator) (.log failure) =>
      isRetryNumerator numerator && isRetryFailure failure
  | .logb (.literal 2) scale => isAmplitudeScale scale
  | expression => isAmplitudeScale expression

/-- Literals and direct family parameters cannot be replaced with arbitrary statistics. -/
def familyVariable (context : GrammarContext) (expression : Expr) : Bool :=
  match administrativeForm expression with
  | .fvar id => context.family.contains id
  | _ => false

-- These checks recurse through the same natural-expression validator. Passing it
-- explicitly keeps the mutual dispatch small and the validation order unchanged.
private partial def checkConditionWith
    (checkNatural checkSupport : GrammarContext → Expr → MetaM Unit)
    (context : GrammarContext) (expression : Expr) : MetaM Unit := do
  let expression := administrativeForm expression
  unless ← isProp expression do
    throwError "ENTRYPOINT_BUDGET: conditional guard is not a proposition"
  let arguments := expression.getAppArgs
  if expression.isConstOf ``True || expression.isConstOf ``False then return
  if expression.isAppOfArity ``And 2 || expression.isAppOfArity ``Or 2 then
    checkConditionWith checkNatural checkSupport context arguments[0]!
    checkConditionWith checkNatural checkSupport context arguments[1]!
    return
  if expression.isAppOfArity ``Not 1 then
    checkConditionWith checkNatural checkSupport context arguments[0]!
    return
  if expression.isAppOfArity ``Eq 3 then
    unless ← isDefEq arguments[0]! (mkConst ``Nat) do
      throwError "ENTRYPOINT_BUDGET: only dimension equality is a budget guard"
    checkNatural context arguments[1]!
    checkNatural context arguments[2]!
    return
  if (expression.isAppOfArity `LT.lt 4 || expression.isAppOfArity `LE.le 4) then
    unless ← isDefEq arguments[0]! (mkConst ``Nat) do
      throwError "ENTRYPOINT_BUDGET: only dimension order is a budget guard"
    checkCanonicalInstance arguments[1]!
    checkNatural context arguments[2]!
    checkNatural context arguments[3]!
    return
  if expression.isAppOfArity `Finset.Nonempty 2 then
    checkSupport context arguments[1]!
    return
  throwError "ENTRYPOINT_BUDGET: unreviewed conditional guard {expression}"

private def checkSupportWith (checkNatural : GrammarContext → Expr → MetaM Unit)
    (context : GrammarContext) (expression : Expr) : MetaM Unit := do
  let expression := administrativeForm expression
  unless expression.isAppOfArity `QuantumAlg.PauliString.support 2 do
    throwError "ENTRYPOINT_BUDGET: unreviewed support statistic"
  requireOwner `QuantumAlg.PauliString.support `QuantumAlg.Components.Pauli.String
  let arguments := expression.getAppArgs
  checkNatural context arguments[0]!
  unless familyVariable context arguments[1]! do
    throwError "ENTRYPOINT_BUDGET: support argument is not declared family data"

private def checkPositiveWith (checkNatural : GrammarContext → Expr → MetaM Unit)
    (context : GrammarContext) (expression : Expr) : MetaM Unit := do
  let expression := administrativeForm expression
  if ← checkDLPCardinality context expression then return
  match expression with
  | .fvar id =>
      if context.positives.contains id then return
  | _ => pure ()
  if expression.isAppOfArity ``OfNat.ofNat 3 then
    let arguments := expression.getAppArgs
    unless (naturalLiteral? arguments[1]!).isSome do
      throwError "ENTRYPOINT_BUDGET: positive numeral payload is not literal"
    checkCanonicalInstance arguments[2]!
    return
  unless expression.isAppOfArity `PNat.mk 2 || expression.isAppOfArity ``Subtype.mk 4 do
    throwError "ENTRYPOINT_BUDGET: literal positive dimension required"
  let arguments := expression.getAppArgs
  checkNatural context arguments[arguments.size - 2]!
  unless ← isProof arguments[arguments.size - 1]! do
    throwError "ENTRYPOINT_BUDGET: positive dimension certificate is not a proof"

private def checkBoundedSumWith (checkNatural : GrammarContext → Expr → MetaM Unit)
    (context : GrammarContext) (expression : Expr) : MetaM Unit := do
  let arguments := expression.getAppArgs
  unless expression.isAppOfArity `Finset.sum 5 &&
      (← isDefEq arguments[1]! (mkConst ``Nat)) do
    throwError "ENTRYPOINT_BUDGET: expected a Nat-valued finite sum"
  checkArithmeticHead expression
  checkCanonicalInstance arguments[2]!
  let domain := arguments[0]!
  let collection := administrativeForm arguments[3]!
  if collection.isAppOfArity `Finset.range 1 then
    checkNatural context collection.getAppArgs[0]!
  else if collection.getAppFn.isConstOf `Finset.univ then
    let domain ← whnfR domain
    unless domain.isAppOfArity ``Fin 1 do
      throwError "ENTRYPOINT_BUDGET: univ sum requires a finite dimension index"
    checkNatural context domain.getAppArgs[0]!
    for argument in collection.getAppArgs do
      let type ← inferType argument
      unless type.isSort do checkCanonicalInstance argument
  else
    throwError "ENTRYPOINT_BUDGET: unreviewed finite-sum collection"
  let body := administrativeForm arguments[4]!
  let .lam name parameterType body kind := body
    | throwError "ENTRYPOINT_BUDGET: finite-sum body must be literal lambda syntax"
  unless ← isDefEq parameterType domain do
    throwError "ENTRYPOINT_BUDGET: finite-sum binder has wrong domain"
  withLocalDecl name kind parameterType fun index =>
    checkNatural { context with bounded := context.bounded.push index.fvarId! }
      (body.instantiate1 index)

private partial def readRealWith (checkNatural : GrammarContext → Expr → MetaM Unit)
    (context : GrammarContext) (expression : Expr) : MetaM RealTerm := do
  requireType expression `Real
  let expression := administrativeForm expression
  match expression with
  | .fvar id =>
      if context.precision.contains id then return .precision id
      if context.family.contains id then return .family id
      throwError "ENTRYPOINT_BUDGET: undeclared real-precision input"
  | _ => pure ()
  let arguments := expression.getAppArgs
  if expression.isConstOf `Real.pi then
    checkArithmeticHead expression
    return .circleConstant
  if expression.isAppOfArity ``OfNat.ofNat 3 then
    let .lit (.natVal value) := arguments[1]!
      | throwError "ENTRYPOINT_BUDGET: real numeral is not literal"
    checkCanonicalInstance arguments[2]!
    return .literal value
  if expression.isAppOfArity `Nat.cast 3 || expression.isAppOfArity `NatCast.natCast 3 then
    checkCanonicalInstance arguments[1]!
    checkNatural context arguments[2]!
    return .natural arguments[2]!
  if expression.isAppOfArity `Real.log 1 then
    checkArithmeticHead expression
    return .log (← readRealWith checkNatural context arguments[0]!)
  if expression.isAppOfArity `Real.logb 2 then
    checkArithmeticHead expression
    return .logb (← readRealWith checkNatural context arguments[0]!)
      (← readRealWith checkNatural context arguments[1]!)
  if expression.isAppOfArity `Inv.inv 3 || expression.isAppOfArity `Neg.neg 3 then
    checkCanonicalInstance arguments[1]!
    let value ← readRealWith checkNatural context arguments[2]!
    return if expression.isAppOf `Inv.inv then .inv value else .neg value
  let binary : Array Name := #[`HAdd.hAdd, `HSub.hSub, `HMul.hMul, `HDiv.hDiv]
  if binary.any (expression.isAppOf ·) then
    let (left, right) ← homogeneousOperands expression `Real
    let left ← readRealWith checkNatural context left
    let right ← readRealWith checkNatural context right
    if expression.isAppOf `HAdd.hAdd then return .add left right
    if expression.isAppOf `HSub.hSub then return .sub left right
    if expression.isAppOf `HMul.hMul then return .mul left right
    return .div left right
  if expression.isAppOfArity `HPow.hPow 6 then
    unless ← isDefEq arguments[0]! (mkConst `Real) do
      throwError "ENTRYPOINT_BUDGET: real power has wrong carrier"
    unless ← isDefEq arguments[1]! (mkConst ``Nat) do
      throwError "ENTRYPOINT_BUDGET: only natural exponents are reviewed"
    checkCanonicalInstance arguments[3]!
    checkNatural context arguments[5]!
    return .pow (← readRealWith checkNatural context arguments[4]!) arguments[5]!
  throwError "ENTRYPOINT_BUDGET: unreviewed real arithmetic {expression}"

mutual
  /-- Check a dimension-dependent proposition without allowing arbitrary hidden callbacks. -/
  partial def checkCondition (context : GrammarContext) (expression : Expr) : MetaM Unit :=
    checkConditionWith checkNatural checkSupport context expression

  /-- Check `PauliString.support` on declared family data with a valid natural size parameter. -/
  partial def checkSupport (context : GrammarContext) (expression : Expr) : MetaM Unit :=
    checkSupportWith checkNatural context expression

  /-- Boolean dimensions and literal model grants have closed syntax. -/
  partial def checkBoolean (context : GrammarContext) (expression : Expr) : MetaM Unit := do
    let expression := administrativeForm expression
    if expression.isConstOf ``Bool.true || expression.isConstOf ``Bool.false then return
    let arguments := expression.getAppArgs
    if expression.isAppOfArity ``Bool.not 1 then
      checkBoolean context arguments[0]!
      return
    if expression.isAppOfArity ``Bool.and 2 || expression.isAppOfArity ``Bool.or 2 then
      checkBoolean context arguments[0]!
      checkBoolean context arguments[1]!
      return
    if expression.isAppOfArity ``decide 2 then
      checkCondition context arguments[0]!
      unless (← inferType arguments[1]!).isAppOf ``Decidable do
        throwError "ENTRYPOINT_BUDGET: malformed decidable guard"
      return
    throwError "ENTRYPOINT_BUDGET: unreviewed Boolean expression"

  /-- Positive dimensions expose only a checked natural field and a proof. -/
  partial def checkPositive (context : GrammarContext) (expression : Expr) : MetaM Unit :=
    checkPositiveWith checkNatural context expression

  /-- Inspect every primitive part of an event or axis coordinate. -/
  partial def checkCoordinate (context : GrammarContext) (expression : Expr) : MetaM Unit := do
    if ← isProof expression then return
    let type ← whnfR (← inferType expression)
    if type.isSort then return
    if type.isConstOf ``Nat then
      checkNatural context expression
      return
    if type.isConstOf ``Bool then
      checkBoolean context expression
      return
    if ← isDefEq type (mkConst `PNat) then
      checkPositive context expression
      return
    let expression := administrativeForm expression
    if expression.isAppOfArity `QuantumAlg.ExecutionModel.kind 1 then
      requireOwner `QuantumAlg.ExecutionModel.kind `QuantumAlg.Core.Base.Model
      let some approved := context.executionModel
        | throwError "ENTRYPOINT_BUDGET: coordinate kind needs a checked execution model"
      unless ← isDefEq expression.getAppArgs[0]! approved do
        throwError "ENTRYPOINT_BUDGET: coordinate kind refers to a different execution model"
      return
    let .const declaration _ := expression.getAppFn
      | throwError "ENTRYPOINT_BUDGET: coordinate is not literal constructor syntax"
    let some (.ctorInfo _) := (← getEnv).find? declaration
      | throwError "ENTRYPOINT_BUDGET: coordinate helper {declaration} is not literal"
    let owner := definingOwner (← getEnv) declaration
    let approved := owner == `QuantumAlg.Core.Base.Accounting.Kind ||
      owner == `QuantumAlg.Core.Base.Accounting.Event ||
      owner == `QuantumAlg.Core.Base.Layout.Signature ||
      statisticCoordinateConstructors.contains (declaration, owner) ||
      isModelCoordinate declaration owner || isDLPQueryCoordinate context declaration owner ||
      isECDLPQueryCoordinate context declaration owner ||
      (`Init).isPrefixOf owner
    unless approved do
      throwError "ENTRYPOINT_BUDGET: unsupported coordinate constructor {declaration} in {owner}"
    for argument in expression.getAppArgs do checkCoordinate context argument

  /-- Check the listed family statistics, Pauli-support cardinality and Pauli-term list length. -/
  partial def checkStatistic (context : GrammarContext) (expression : Expr) : MetaM Bool := do
    let expression := administrativeForm expression
    let .const declaration _ := expression.getAppFn | return false
    let arguments := expression.getAppArgs
    if let some rule := statisticRules.find? (·.declaration == declaration) then
      requireOwner declaration rule.owner
      unless arguments.size == rule.arity &&
          familyVariable context arguments[rule.familyArgument]! do
        throwError "ENTRYPOINT_BUDGET: malformed family statistic {declaration}"
      for index in [:arguments.size] do
        unless index == rule.familyArgument do
          checkCoordinate context arguments[index]!
      return true
    if expression.isAppOfArity `Finset.card 2 then
      checkSupport context arguments[1]!
      return true
    if expression.isAppOfArity ``List.length 2 then
      let terms := administrativeForm arguments[1]!
      if let .fvar id := terms then
        if context.qspPhaseList == some id then
          unless ← isDefEq arguments[0]! (mkConst `Real) do
            throwError "ENTRYPOINT_BUDGET: expected a real phase list"
          return true
      unless terms.isAppOfArity `QuantumAlg.PauliSum.terms 2 &&
          familyVariable context terms.getAppArgs[1]! do
        throwError "ENTRYPOINT_BUDGET: list length is not a reviewed term statistic"
      requireOwner `QuantumAlg.PauliSum.terms `QuantumAlg.Components.Pauli.Sum
      checkNatural context terms.getAppArgs[0]!
      return true
    return false

  /-- A bounded sum stores and checks its body; the collection cannot be an input callback. -/
  partial def checkBoundedSum (context : GrammarContext) (expression : Expr) : MetaM Unit :=
    checkBoundedSumWith checkNatural context expression

  /-- Check Nat-valued budget syntax using the declared size, family and bounded-index roles. -/
  partial def checkNatural (context : GrammarContext) (expression : Expr) : MetaM Unit := do
    requireType expression ``Nat
    let expression := administrativeForm expression
    if ← checkECDLPNatural context expression then return
    if ← checkPointAdditionNatural context expression then return
    match expression with
    | .lit (.natVal _) => return
    | .fvar id =>
        if context.naturals.contains id || context.bounded.contains id then return
        throwError "ENTRYPOINT_BUDGET: this binder is not a size parameter"
    | _ => pure ()
    let arguments := expression.getAppArgs
    if expression.isAppOfArity ``OfNat.ofNat 3 then
      unless ← isDefEq arguments[0]! (mkConst ``Nat) do
        throwError "ENTRYPOINT_BUDGET: numeral has wrong carrier"
      checkCanonicalInstance arguments[2]!
      unless (naturalLiteral? arguments[1]!).isSome do
        throwError "ENTRYPOINT_BUDGET: numeral payload is not literal"
      return
    let unary : Array Name := #[`Nat.succ, `Nat.pred, `Nat.size, `Nat.sqrt]
    if ← checkOrderedDLPRepeat context expression then return
    let binary : Array Name := #[`Nat.add, `Nat.sub, `Nat.mul, `Nat.div, `Nat.mod,
      `Nat.pow, `Nat.log, `Nat.clog, `Nat.choose, `Nat.min, `Nat.max]
    if unary.any (expression.isAppOfArity · 1) then
      checkArithmeticHead expression
      checkNatural context arguments[0]!
      return
    if binary.any (expression.isAppOfArity · 2) then
      checkArithmeticHead expression
      checkNatural context arguments[0]!
      checkNatural context arguments[1]!
      return
    let overloaded : Array Name := #[`HAdd.hAdd, `HSub.hSub, `HMul.hMul,
      `HDiv.hDiv, `HMod.hMod, `HPow.hPow]
    if overloaded.any (expression.isAppOf ·) then
      let (left, right) ← homogeneousOperands expression ``Nat
      checkNatural context left
      checkNatural context right
      return
    if expression.isAppOfArity `Min.min 4 || expression.isAppOfArity `Max.max 4 then
      checkCanonicalInstance arguments[1]!
      checkNatural context arguments[2]!
      checkNatural context arguments[3]!
      return
    if expression.isAppOfArity ``ite 5 then
      checkCondition context arguments[1]!
      checkNatural context arguments[3]!
      checkNatural context arguments[4]!
      return
    if expression.isAppOfArity ``dite 5 then
      checkCondition context arguments[1]!
      withLocalDeclD `guard arguments[1]! fun proof =>
        checkNatural context (mkApp arguments[3]! proof)
      withLocalDeclD `guard (mkApp (mkConst ``Not) arguments[1]!) fun proof =>
        checkNatural context (mkApp arguments[4]! proof)
      return
    if expression.isAppOfArity `PNat.val 1 then
      checkPositive context arguments[0]!
      return
    if expression.isAppOfArity ``Subtype.val 3 then
      let value := arguments[2]!
      unless ← isDefEq (← inferType value) (mkConst `PNat) do
        throwError "ENTRYPOINT_BUDGET: unreviewed subtype projection"
      checkPositive context value
      return
    if expression.isAppOfArity ``Fin.val 2 then
      let .fvar id := administrativeForm arguments[1]!
        | throwError "ENTRYPOINT_BUDGET: Fin value must be a bounded index"
      unless context.bounded.contains id do
        throwError "ENTRYPOINT_BUDGET: Fin value is not a checked sum index"
      return
    if expression.isAppOf `Nat.ceil then
      if context.finiteCyclicDLP.any (·.flavor == .ordered) then orderedCalibrationError
      checkArithmeticHead expression
      checkPrimitivePrefix expression 1
      let real ← readReal context arguments[arguments.size - 1]!
      unless isCalibration real do
        throwError "ENTRYPOINT_CALIBRATION: unreviewed precision-to-Nat conversion"
      return
    if expression.isAppOf `Finset.sum then
      checkBoundedSum context expression
      return
    if ← checkDLPSizeAtom context expression then return
    if ← checkStatistic context expression then return
    throwError "ENTRYPOINT_BUDGET: unreviewed Nat expression {expression}"

  /-- Parse real arithmetic while retaining its typed calibration structure. -/
  partial def readReal (context : GrammarContext) (expression : Expr) : MetaM RealTerm :=
    readRealWith checkNatural context expression
end

/-- Event constructors belong to the already checked model, never to a run projection. -/
def checkEvent (context : GrammarContext) (expression : Expr) : MetaM Unit := do
  let expression := administrativeForm expression
  let heads : Array Name := #[`QuantumAlg.Resource.Event.classicalOperation,
    `QuantumAlg.Resource.Event.classicalQuery, `QuantumAlg.Resource.Event.gate,
    `QuantumAlg.Resource.Event.oracle, `QuantumAlg.Resource.Event.preparation,
    `QuantumAlg.Resource.Event.measurement]
  unless heads.any (expression.isAppOfArity · 2) do
    throwError "ENTRYPOINT_BUDGET: literal native event coordinate required"
  let arguments := expression.getAppArgs
  if let some sampler := context.retainedSampler then
    let coordinate := administrativeForm arguments[1]!
    let name := `QuantumAlg.BitWord.selectedCoordinate
    requireOwner name `QuantumAlg.Components.Classical.Model.BitWord.Selection
    unless expression.isAppOfArity `QuantumAlg.Resource.Event.classicalOperation 2 &&
        arguments[0]! == sampler.model && coordinate.isAppOfArity name 3 do
      throwError "ENTRYPOINT_BUDGET: expected the retained sampler's selected word operation"
    let parts := coordinate.getAppArgs
    unless parts[0]! == sampler.model && parts[1]! == sampler.selected do
      throwError "ENTRYPOINT_BUDGET: selected coordinate uses a different native word grant"
    checkCoordinate context parts[2]!
    return
  checkCoordinate context arguments[1]!

/-- Every coordinate in an ofCounts list is checked, including unused coordinates. -/
partial def checkEventPool (context : GrammarContext) (expression : Expr) : MetaM Unit := do
  let expression := administrativeForm expression
  let arguments := expression.getAppArgs
  if expression.isAppOfArity `QuantumAlg.ResourcePool.ofCounts 2 then
    requireOwner `QuantumAlg.ResourcePool.ofCounts `QuantumAlg.Core.Base.Accounting.ResourcePool
    for entry in ← literalList arguments[1]! do
      let (coordinate, count) ← literalPair entry
      checkEvent context coordinate
      checkNatural context count
    return
  if expression.isAppOfArity `QuantumAlg.ResourcePool.singleton 3 then
    checkEvent context arguments[1]!
    checkNatural context arguments[2]!
    return
  if expression.isAppOfArity `QuantumAlg.ResourcePool.ofList 2 then
    for event in ← literalList arguments[1]! do checkEvent context event
    return
  if expression.isAppOfArity `QuantumAlg.ResourcePool.scale 3 then
    checkNatural context arguments[1]!
    checkEventPool context arguments[2]!
    return
  if expression.isAppOfArity `QuantumAlg.ResourcePool.max 3 then
    checkEventPool context arguments[1]!
    checkEventPool context arguments[2]!
    return
  if expression.isAppOfArity `HAdd.hAdd 6 then
    checkCanonicalInstance arguments[3]!
    checkEventPool context arguments[4]!
    checkEventPool context arguments[5]!
    return
  if expression.isAppOfArity `HSMul.hSMul 6 then
    unless ← isDefEq arguments[0]! (mkConst ``Nat) do
      throwError "ENTRYPOINT_BUDGET: event multiplicity must be Nat"
    checkCanonicalInstance arguments[3]!
    checkNatural context arguments[4]!
    checkEventPool context arguments[5]!
    return
  if expression.isAppOfArity ``OfNat.ofNat 3 && (naturalLiteral? arguments[1]!).isSome &&
      naturalLiteral? arguments[1]! == some 0 then
    checkCanonicalInstance arguments[2]!
    return
  if expression.isAppOfArity ``ite 5 then
    checkCondition context arguments[1]!
    checkEventPool context arguments[3]!
    checkEventPool context arguments[4]!
    return
  throwError "ENTRYPOINT_BUDGET: literal event pool required"

/-- Literal dimension-specific space counts have the same grammar as event counts. -/
partial def checkSpacePool (context : GrammarContext) (expression : Expr) : MetaM Unit := do
  let expression := administrativeForm expression
  let arguments := expression.getAppArgs
  if expression.isAppOfArity ``ite 5 then
    checkCondition context arguments[1]!
    checkSpacePool context arguments[3]!
    checkSpacePool context arguments[4]!
    return
  unless expression.isAppOfArity `QuantumAlg.SpacePool.ofCounts 2 do
    throwError "ENTRYPOINT_BUDGET: write space budgets with literal SpacePool.ofCounts"
  requireOwner `QuantumAlg.SpacePool.ofCounts `QuantumAlg.Core.Base.Accounting.Space
  for entry in ← literalList expression.getAppArgs[1]! do
    let (coordinate, count) ← literalPair entry
    let coordinate := administrativeForm coordinate
    unless coordinate.getAppFn.isConstOf `QuantumAlg.SpaceAxis.classicalBits ||
        coordinate.getAppFn.isConstOf `QuantumAlg.SpaceAxis.quantumSystems do
      throwError "ENTRYPOINT_BUDGET: unknown literal space axis"
    checkCoordinate context coordinate
    checkNatural context count

/-- The retained sampler charges its original caller space and a literal independent increment. -/
private def checkRetainedSamplerSpace (context : GrammarContext)
    (sampler : RetainedSamplerParameters) (base : Name) (expression : Expr) : MetaM Unit := do
  requireOwner base `QuantumAlg.Core.Base.Accounting.Context
  let expression := administrativeForm expression
  unless expression.isAppOfArity `HAdd.hAdd 6 do
    throwError "ENTRYPOINT_BUDGET: add the literal increment to the original caller space"
  let arguments := expression.getAppArgs
  let kind := mkApp (mkConst `QuantumAlg.ExecutionModel.kind) sampler.model
  let pool := mkApp (mkConst `QuantumAlg.SpacePool) kind
  for type in arguments.extract 0 3 do
    unless ← isDefEq type pool do
      throwError "ENTRYPOINT_BUDGET: retained sampler addition requires its native space pool"
  -- Check the specific pointwise instance, including its constant coordinate operation.
  let actual := administrativeForm (← instantiateMVars arguments[3]!)
  unless actual.isAppOfArity ``instHAdd 2 do
    throwError "ENTRYPOINT_INSTANCE: retained sampler space requires homogeneous addition"
  let pointwise := administrativeForm actual.getAppArgs[1]!
  requireOwner `Pi.instAdd `Mathlib.Algebra.Notation.Pi.Defs
  unless pointwise.isAppOfArity `Pi.instAdd 3 do
    throwError "ENTRYPOINT_INSTANCE: retained sampler space requires pointwise addition"
  match administrativeForm pointwise.getAppArgs[2]! with
  | .lam _ _ body _ =>
    unless (administrativeForm body).isConstOf ``instAddNat do
      throwError "ENTRYPOINT_INSTANCE: retained sampler requires canonical Nat addition"
  | _ => throwError "ENTRYPOINT_INSTANCE: expected the fixed Nat addition family"
  let caller := administrativeForm arguments[4]!
  unless caller.isAppOfArity base 2 && caller.getAppArgs[1]! == sampler.caller do
    throwError "ENTRYPOINT_BUDGET: space base must be the checked caller projection"
  checkSpacePool context arguments[5]!

/-- The complete final independent budget schema is mandatory. -/
def checkBudgetFields (context : GrammarContext) (problemFields : Array (Name × Expr)) :
    MetaM Unit := do
  let resources ← literalFields budgetName (← requireField problemFields `resources)
  checkEventPool context (← requireField resources `events)
  let resident ← requireField resources `resident
  let auxiliary ← requireField resources `auxiliary
  if let some sampler := context.retainedSampler then
    checkRetainedSamplerSpace context sampler `QuantumAlg.RuntimeCtx.residentSpace resident
    checkRetainedSamplerSpace context sampler `QuantumAlg.RuntimeCtx.auxiliarySpace auxiliary
  else
    checkSpacePool context resident
    checkSpacePool context auxiliary
  checkNatural context (← requireField resources `codeSize)
  checkNatural context (← requireField problemFields `quantumTimeLimit)

end QuantumAlg.Entrypoint
end
