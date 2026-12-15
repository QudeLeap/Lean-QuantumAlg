/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

public import QuantumAlg.Util.Entrypoint.Budget

/-!
# Recursive validation of execution-model expressions

Aliases and model-producing functions are inspected recursively. A known outer
constructor cannot hide an unapproved grant, and raw model records are never
accepted as replacements for a declaration-owned native language.
-/

open Lean Meta

public meta section
namespace QuantumAlg.Entrypoint

/-- Accept `QuantumSignature.qubits` with a size expression checked by the budget grammar. -/
def checkSignature (context : GrammarContext) (expression : Expr) : MetaM Unit := do
  let expression := administrativeForm expression
  unless expression.isAppOfArity `QuantumAlg.QuantumSignature.qubits 1 do
    throwError "ENTRYPOINT_MODEL: unsupported physical signature constructor"
  requireOwner `QuantumAlg.QuantumSignature.qubits `QuantumAlg.Core.Base.Layout.Signature
  checkNatural context expression.getAppArgs[0]!

/-- Only the declared native leaves of the checked finite-cyclic endpoint use this grammar. -/
def checkDLPModel (context : GrammarContext) (expectedType : Name)
    (expression : Expr) : MetaM Bool := do
  let some parameters := context.finiteCyclicDLP | return false
  let expression := administrativeForm expression
  let .const declaration _ := expression.getAppFn | return false
  let arguments := expression.getAppArgs
  if declaration == `QuantumAlg.AlgorithmGate.model && parameters.flavor == .ordered then
    requireOwner declaration `QuantumAlg.Components.GateModel.Algorithm
    unless expectedType == `QuantumAlg.GateModel && arguments.isEmpty do
      throwError "ENTRYPOINT_MODEL: malformed full-order gate model"
    return true
  if declaration == `QuantumAlg.FiniteCyclicDLP.OrderOracle.model then
    requireOwner declaration `QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Oracle
    unless parameters.flavor == .ordered && expectedType == `QuantumAlg.OracleModel &&
        arguments == #[parameters.carrier, parameters.group, parameters.finite,
          parameters.source] do
      throwError "ENTRYPOINT_MODEL: full-order query model must use the checked source and group"
    return true
  if declaration == `QuantumAlg.AlgorithmGate.Ratio.model then
    requireOwner declaration `QuantumAlg.Components.GateModel.Algorithm.Ratio
    unless parameters.flavor == .binary &&
        expectedType == `QuantumAlg.GateModel && arguments.size == 2 do
      throwError "ENTRYPOINT_MODEL: malformed finite-cyclic ratio model"
    for argument in arguments do checkNatural context argument
    let widthName := `QuantumAlg.FiniteCyclicDLP.Binary.groupWidth
    requireOwner widthName `QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Encoding
    let .sort (.succ level) ← inferType parameters.carrier
      | throwError "ENTRYPOINT_MODEL: invalid finite-cyclic carrier universe"
    let width := mkAppN (mkConst widthName [level])
      #[parameters.carrier, parameters.group, parameters.source]
    let wordWidth := mkApp2 (mkConst ``Nat.add) width (mkNatLit 1)
    unless (← isDefEq arguments[0]! (mkNatLit 1)) && (← isDefEq arguments[1]! wordWidth) do
      throwError "ENTRYPOINT_MODEL: finite-cyclic ratio widths differ from the source geometry"
    return true
  if declaration == `QuantumAlg.FiniteCyclicDLP.Binary.Runtime.Geometry.oracleModel then
    requireOwner declaration `QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Geometry
    unless parameters.flavor == .binary &&
        expectedType == `QuantumAlg.OracleModel && arguments.size == 1 do
      throwError "ENTRYPOINT_MODEL: malformed finite-cyclic quantum query model"
    requireDLPGeometry parameters arguments[0]!
    return true
  unless declaration == `QuantumAlg.ClassicalFiniteGroupOracle.model do return false
  requireOwner declaration `QuantumAlg.Components.Classical.Oracle.FiniteGroup
  unless expectedType == `QuantumAlg.ClassicalOracleModel &&
      hasDLPGroupArguments parameters expression do
    throwError "ENTRYPOINT_MODEL: finite-group service must use the checked ambient carrier"
  return true

/-- Each DLP candidate has exactly its four original native grants. -/
def checkDLPExecutionFields (context : GrammarContext) (arguments : Array Expr) : MetaM Unit := do
  unless ← checkDLPModel context `QuantumAlg.GateModel arguments[0]! do
    let ordered := context.finiteCyclicDLP.any (·.flavor == .ordered)
    if ordered then
      throwError "ENTRYPOINT_MODEL: expected the native full-order gate model"
    throwError "ENTRYPOINT_MODEL: expected the native finite-cyclic ratio gate model"
  unless ← checkDLPModel context `QuantumAlg.OracleModel arguments[1]! do
    throwError "ENTRYPOINT_MODEL: expected the native finite-cyclic quantum query"
  requireOwner `QuantumAlg.BitWord.model `QuantumAlg.Components.Classical.Model.BitWord
  unless (administrativeForm arguments[2]!).isConstOf `QuantumAlg.BitWord.model do
    throwError "ENTRYPOINT_MODEL: finite-cyclic DLP requires the native word operations"
  unless ← checkDLPModel context `QuantumAlg.ClassicalOracleModel arguments[3]! do
    throwError "ENTRYPOINT_MODEL: expected the native finite-group service"

/-- Original opaque-query ECDLP always uses the one declared native model of its source. -/
private def checkECDLPModel (parameters : ECDLPParameters) (expectedType : Name)
    (expression : Expr) : MetaM Unit := do
  let name := ecdlpQueryNamespace ++ `Sampling.executionModel
  requireOwner name `QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Sampling
  unless expectedType == `QuantumAlg.ExecutionModel &&
      expression == (← mkAppM name #[parameters.source]) do
    throwError "ENTRYPOINT_MODEL: expected the original declared model of the checked ECDLP source"

/-- Model aliases have a bounded, fail-closed normalization walk. -/
partial def checkModel (context : GrammarContext) (expectedType : Name)
    (expression : Expr) (fuel : Nat := 128) : MetaM Unit := do
  if fuel == 0 then
    throwError "ENTRYPOINT_MODEL: model normalization exhausted its structural budget"
  unless ← isDefEq (← inferType expression) (mkConst expectedType) do
    throwError "ENTRYPOINT_MODEL: expected a {expectedType} grant"
  let expression := administrativeForm expression
  if let some sampler := context.retainedSampler then
    unless expectedType == `QuantumAlg.ExecutionModel && expression == sampler.model do
      throwError "ENTRYPOINT_MODEL: retained sampler requires the checked ambient model"
    return
  if let some ecdlp := context.ecdlp then
    return ← checkECDLPModel ecdlp expectedType expression
  if ← checkDLPModel context expectedType expression then return
  let arguments := expression.getAppArgs
  if let .const declaration _ := expression.getAppFn then
    if let some rule := modelRules.find? (·.declaration == declaration) then
      requireOwner declaration rule.owner
      unless rule.resultType == expectedType && arguments.size == rule.arguments.size do
        throwError "ENTRYPOINT_MODEL: model builder type or arity differs"
      for index in [:arguments.size] do
        match rule.arguments[index]! with
        | .natural => checkNatural context arguments[index]!
        | .positive => checkPositive context arguments[index]!
        | .boolean => checkBoolean context arguments[index]!
        | .signature => checkSignature context arguments[index]!
      return
  if expectedType == `QuantumAlg.ExecutionModel then
    if expression.isAppOfArity `QuantumAlg.ExecutionModel.classical 2 then
      if context.finiteCyclicDLP.isSome then
        throwError "ENTRYPOINT_MODEL: finite-cyclic DLP requires the native quantum model"
      checkModel context `QuantumAlg.ClassicalOpModel arguments[0]! (fuel - 1)
      checkModel context `QuantumAlg.ClassicalOracleModel arguments[1]! (fuel - 1)
      return
    if expression.isAppOfArity `QuantumAlg.ExecutionModel.quantum 4 then
      if context.finiteCyclicDLP.isSome then
        return ← checkDLPExecutionFields context arguments
      checkModel context `QuantumAlg.GateModel arguments[0]! (fuel - 1)
      checkModel context `QuantumAlg.OracleModel arguments[1]! (fuel - 1)
      checkModel context `QuantumAlg.ClassicalOpModel arguments[2]! (fuel - 1)
      checkModel context `QuantumAlg.ClassicalOracleModel arguments[3]! (fuel - 1)
      return
  if expectedType == `QuantumAlg.ClassicalOracleModel &&
      expression.isAppOfArity `QuantumAlg.ClassicalOracleModel.sum 2 then
    checkModel context expectedType arguments[0]! (fuel - 1)
    checkModel context expectedType arguments[1]! (fuel - 1)
    return
  if expression.isAppOfArity ``ite 5 then
    checkCondition context arguments[1]!
    checkModel context expectedType arguments[3]! (fuel - 1)
    checkModel context expectedType arguments[4]! (fuel - 1)
    return
  if expression.isAppOfArity `cond 4 || expression.isAppOfArity `Bool.cond 4 then
    checkBoolean context arguments[1]!
    checkModel context expectedType arguments[2]! (fuel - 1)
    checkModel context expectedType arguments[3]! (fuel - 1)
    return
  if let .const declaration _ := expression.getAppFn then
    if let some (.ctorInfo _) := (← getEnv).find? declaration then
      throwError "ENTRYPOINT_MODEL: raw or updated model record {declaration} is not approved"
  if let some unfolded ← unfoldDefinition? expression (ignoreTransparency := true) then
    unless unfolded == expression do
      checkModel context expectedType unfolded (fuel - 1)
      return
  let reduced ← whnfR expression
  unless reduced == expression do
    checkModel context expectedType reduced (fuel - 1)
    return
  throwError "ENTRYPOINT_MODEL: opaque, input-dependent, or unapproved model {expression}"

end QuantumAlg.Entrypoint
end
