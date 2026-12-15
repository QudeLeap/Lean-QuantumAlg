/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.Construction
public import QuantumAlg.Components.Gates.Operator
public import QuantumAlg.Core.Execution.Circuit
import all QuantumAlg.Components.Gates.Construction
import all QuantumAlg.Components.Gates.Operator
import all QuantumAlg.Core.Execution.Circuit

/-!
# Stored Boolean and finite-two controls of fixed one-qubit corrections

A selector contains an actual classical operand. Its two native arms are
always a source-fixed one-qubit operator and identity on the same physical qubit.
Either operand form preserves the quantum placement and classical Store.
A finite-two selector reads its existing outcome directly without a copy cell.
-/

namespace QuantumAlg.Gate.ClassicalMask

open Execution

noncomputable section

/-- Two explicit stored operand forms for the same fixed one-qubit correction. -/
public inductive Selector (ctx : RuntimeCtx .quantum) where
  /-- A Boolean operand, including an existing paid copied-bit cell. -/
  | bit (input : CInputRef ctx .bit)
  /-- An actual two-valued outcome; value one selects the fixed native arm. -/
  | outcome (input : CInputRef ctx (.finite 2))

namespace Selector

/-- The selected arm is determined only by the actual current stored operand. -/
public def isSet {ctx : RuntimeCtx .quantum} : Selector ctx → Store ctx → Bool
  | .bit input, store => (store.read input).toBool
  | .outcome input, store => decide ((store.read input).toFin = 1)

/-- Compile one source-fixed operator and identity using the actual stored operand. -/
public def nativeCode {ctx : RuntimeCtx .quantum} (selector : Selector ctx)
    (operator : UnitaryOperator (Qubits 1))
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  match selector with
  | .bit input =>
      .ifBit input
        (.unitary (Gate.singleQubitAt ctx.quantumLayout oracles operator wire qubit))
        (.unitary (UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout))
  | .outcome input =>
      .ifOutcome input 1
        (.unitary (Gate.singleQubitAt ctx.quantumLayout oracles operator wire qubit))
        (.unitary (UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout))

/-- The X correction is the fixed-operator compiler specialized to X. -/
public def code {ctx : RuntimeCtx .quantum} (selector : Selector ctx)
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  selector.nativeCode Gate.XOp wire qubit oracles operations services

/-- The actual sum path selects the same fixed arm and retains its complete unitary subpath. -/
public def selectedPath {ctx : RuntimeCtx .quantum} (selector : Selector ctx)
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (store : Store ctx) : (selector.code wire qubit oracles operations services).Path :=
  match selector with
  | .bit input => if (store.read input).toBool then Sum.inl () else Sum.inr ()
  | .outcome input =>
      if decide ((store.read input).toFin = 1) then Sum.inl () else Sum.inr ()

/-- The chosen unitary arm contributes one X or no native gate on its actual path. -/
public def xCount {ctx : RuntimeCtx .quantum} (selector : Selector ctx)
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    (selector.code wire qubit oracles operations services).Path → Nat :=
  match selector with
  | .bit _ => fun path => by
      change Unit ⊕ Unit at path
      exact match path with
      | Sum.inl _ => 1
      | Sum.inr _ => 0
  | .outcome _ => fun path => by
      change Unit ⊕ Unit at path
      exact match path with
      | Sum.inl _ => 1
      | Sum.inr _ => 0

end Selector

end

end QuantumAlg.Gate.ClassicalMask
