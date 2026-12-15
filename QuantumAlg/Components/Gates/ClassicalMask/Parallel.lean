/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Selector
public import QuantumAlg.Components.Gates.Construction
public import QuantumAlg.Components.Gates.Operator
public import QuantumAlg.Core.Execution.Circuit
public import QuantumAlg.Core.Base.Classical.Oracle.Composition
import all QuantumAlg.Components.Gates.ClassicalMask.Selector
import all QuantumAlg.Components.Gates.Construction
import all QuantumAlg.Components.Gates.Operator
import all QuantumAlg.Core.Execution.Circuit
import all QuantumAlg.Core.Base.Classical.Oracle.Composition

/-!
# Finite disjoint trees of fixed classical one-qubit corrections

Each leaf contains one actual Boolean or finite-two operand and two fixed unitary arms.
Every internal node certifies a disjoint context partition and uses the
real parallel circuit constructor. The tree depends only on physical placement
and reference operands; it never reads a Store to construct a program. An empty
node retains its entire context as a spectator. Existing service state stays
on the left side of a join with an empty grant; no state is copied or reset.
-/

namespace QuantumAlg.Gate.ClassicalMask

open Execution

noncomputable section

/-- A finite physical partition storing only fixed one-bit arms and actual operands. -/
public inductive Tree : RuntimeCtx .quantum → Type 1 where
  /-- Preserve the entire supplied context without a quantum instruction. -/
  | empty (ctx : RuntimeCtx .quantum) : Tree ctx
  /-- One physical qubit is controlled by one explicit actual stored operand. -/
  | leaf {ctx : RuntimeCtx .quantum} (input : Selector ctx)
      (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2) : Tree ctx
  /-- No key or quantum identity can occur in both actual children. -/
  | pair {left right : RuntimeCtx .quantum}
      (separate : RuntimeCtx.StorageDisjoint left right) (first : Tree left) (second : Tree right) :
      Tree (left.disjointUnion right separate)

namespace Tree

/-- Count physical correction leaves, including leaves whose runtime arm is identity. -/
public def width {ctx : RuntimeCtx .quantum} : Tree ctx → Nat
  | .empty _ => 0
  | .leaf _ _ _ => 1
  | .pair _ first second => first.width + second.width

/-- Compile an actual disjoint tree without inspecting a classical value. -/
public def nativeCode (operator : UnitaryOperator (Qubits 1))
    (oracles : OracleModel) (operations : ClassicalOpModel) :
    {ctx : RuntimeCtx .quantum} → Tree ctx → (services : ClassicalOracleModel) →
      Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false
  | _, .empty ctx, services =>
      Circuit.id (model := .quantum AlgorithmGate.model oracles operations services)
        (allowAllocation := false) ctx
  | _, .leaf input wire qubit, services =>
      input.nativeCode operator wire qubit oracles operations services
  | _, .pair separate first second, services =>
      .parallelQuantum (.rightEmpty services) separate
        (first.nativeCode operator oracles operations services)
        (second.nativeCode operator oracles operations .empty)

/-- The original X tree is the same compiler specialized to the native X operator. -/
public def code (oracles : OracleModel) (operations : ClassicalOpModel)
    {ctx : RuntimeCtx .quantum} (tree : Tree ctx) (services : ClassicalOracleModel) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  tree.nativeCode Gate.XOp oracles operations services

private lemma code_empty_eq (ctx : RuntimeCtx .quantum) (oracles : OracleModel)
    (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    (Tree.empty ctx).code oracles operations services =
      Circuit.id (model := .quantum AlgorithmGate.model oracles operations services)
        (allowAllocation := false) ctx := rfl

/-- The X specialization preserves the original empty constructor exactly. -/
public lemma code_empty (ctx : RuntimeCtx .quantum) (oracles : OracleModel)
    (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    (Tree.empty ctx).code oracles operations services =
      Circuit.id (model := .quantum AlgorithmGate.model oracles operations services)
        (allowAllocation := false) ctx := code_empty_eq ctx oracles operations services

private lemma code_leaf_eq {ctx : RuntimeCtx .quantum} (input : Selector ctx)
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    (Tree.leaf input wire qubit).code oracles operations services =
      input.code wire qubit oracles operations services := rfl

/-- The X specialization preserves the original selector and physical placement exactly. -/
public lemma code_leaf {ctx : RuntimeCtx .quantum} (input : Selector ctx)
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    (Tree.leaf input wire qubit).code oracles operations services =
      input.code wire qubit oracles operations services :=
  code_leaf_eq input wire qubit oracles operations services

private lemma code_pair_eq {left right : RuntimeCtx .quantum}
    (separate : RuntimeCtx.StorageDisjoint left right) (first : Tree left) (second : Tree right)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    (Tree.pair separate first second).code oracles operations services =
      .parallelQuantum (.rightEmpty services) separate
        (first.code oracles operations services) (second.code oracles operations .empty) := rfl

/-- The X specialization preserves the original parallel node and service routing exactly. -/
public lemma code_pair {left right : RuntimeCtx .quantum}
    (separate : RuntimeCtx.StorageDisjoint left right) (first : Tree left) (second : Tree right)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    (Tree.pair separate first second).code oracles operations services =
      .parallelQuantum (.rightEmpty services) separate
        (first.code oracles operations services) (second.code oracles operations .empty) :=
  code_pair_eq separate first second oracles operations services

/-- All complete selected paths contribute their actual native X count. -/
public def xCount (oracles : OracleModel) (operations : ClassicalOpModel) :
    {ctx : RuntimeCtx .quantum} → (tree : Tree ctx) → (services : ClassicalOracleModel) →
      (tree.code oracles operations services).Path → Nat
  | _, .empty _, _, _ => 0
  | _, .leaf input wire qubit, services, path =>
      input.xCount wire qubit oracles operations services path
  | _, .pair _ first second, services, path =>
      first.xCount oracles operations services path.1 +
        second.xCount oracles operations .empty path.2

end Tree

end

end QuantumAlg.Gate.ClassicalMask
