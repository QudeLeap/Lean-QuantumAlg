/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Program
import all QuantumAlg.Components.Gates.ClassicalMask.Partition.Size
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Role.Partition
import all QuantumAlg.Core.Execution.Measurement.Size

/-! # Static syntax size of the actual parallel bank reset -/

namespace QuantumAlg.ZReset.BankParallel

noncomputable section

open Execution Gate.ClassicalMask

private lemma scoped_size {model : ExecutionModel} (ctx : RuntimeCtx model.kind) (count : Nat)
    (fixed : Circuit model (Workspace.context ctx count) (Workspace.context ctx count)) :
    (Workspace.scope ctx count fixed).size = count + fixed.size := by
  induction count with
  | zero => exact (Nat.zero_add _).symm
  | succ count ih =>
      rw [Workspace.scope, ih, Circuit.circuit_workspace_size]
      omega

private lemma correction_size {ctx : RuntimeCtx .quantum} {width : Nat}
    (wires : Fin width ↪ Fin ctx.systemCount)
    (qubits : ∀ index, (ctx.quantumLayout.wire (wires index)).dimension = 2)
    (outputs : Fin width → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective (fun index => (outputs index).key))
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    (roleCorrection (allowAllocation := true) wires qubits outputs distinct oracles operations
      services).size = 6 * width + 3 := by
  rw [roleCorrection, Circuit.circuit_quantumLayoutView_size, Circuit.circuit_embed_size,
    roleTree, maskPartition_tree_code_size]
  simp only [roleLeaves, roleLeavesOfForm, List.length_ofFn]
  omega

private lemma body_size {ctx : RuntimeCtx .quantum} {width : Nat}
    (positions : Fin width ≃ Fin ctx.systemCount)
    (qubits : ∀ wire, (ctx.quantumLayout.wire wire).dimension = 2)
    (cells : Fin width → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective (fun index => (cells index).key))
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    (body (allowAllocation := true) (oracles := oracles) (operations := operations)
      (services := services) positions qubits cells distinct).size = 8 * ctx.systemCount + 5 := by
  have count : width = ctx.systemCount := by
    simpa only [Fintype.card_fin] using Fintype.card_congr positions
  have selection :
      (selected (allowAllocation := true) (oracles := oracles) (operations := operations)
        (services := services) positions qubits cells distinct).size = 6 * ctx.systemCount + 3 := by
    let same : Fin ctx.systemCount ↪ Fin ctx.systemCount := Function.Embedding.refl _
    have qubit (index : Fin ctx.systemCount) :
        (ctx.quantumLayout.wire (same index)).dimension = 2 := qubits index
    exact correction_size same qubit (fun wire => cells (positions.symm wire))
      (distinct.comp positions.symm.injective) oracles operations services
  have measured :
      (measure (allowAllocation := true) (oracles := oracles) (operations := operations)
        (services := services) positions qubits cells).size = 2 * width + 1 := by
    rw [measure, Circuit.measurementSequence_size, QubitReadouts.readouts, List.length_ofFn]
  rw [body, Circuit.circuit_seq_size, measured, selection]
  omega

/-- All reset scopes, measurements and both arms of every selector contribute to the size. -/
lemma code_size {ctx : RuntimeCtx .quantum} {oracles : OracleModel}
    (qubits : ∀ wire, (ctx.quantumLayout.wire wire).dimension = 2)
    (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    (code (oracles := oracles) qubits operations services).size =
      if ctx.systemCount = 0 then 1 else 9 * ctx.systemCount + 5 := by
  by_cases empty : ctx.systemCount = 0
  · rw [ite_eq_left empty, code_zero qubits empty]
    rfl
  · rw [ite_eq_right empty, code_nonzero qubits empty, scoped_size, body_size]
    have unchanged : (Workspace.context ctx ctx.systemCount).systemCount = ctx.systemCount := by
      simpa only [Fintype.card_fin] using
        (Fintype.card_congr (Workspace.wireEquiv ctx ctx.systemCount)).symm
    omega


/-- The complete reset run stores the circuit counted by `code_size`. -/
lemma run_size {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2) :
    (run (oracles := oracles) qubits operations services).code.size =
      if ctx.systemCount = 0 then 1 else 9 * ctx.systemCount + 5 :=
  code_size qubits operations services

/-- A dimension-only allowance for the complete reset syntax, including width zero. -/
lemma run_size_le {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2) :
    (run (oracles := oracles) qubits operations services).code.size ≤ 9 * ctx.systemCount + 5 := by
  rw [run_size]
  split <;> omega

end

end QuantumAlg.ZReset.BankParallel
