/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Paid
public import QuantumAlg.Components.Gates.ClassicalMask.Partition.Size
import all QuantumAlg.Components.Gates.ClassicalMask.Paid
import all QuantumAlg.Components.Gates.ClassicalMask.Input.Copy
import all QuantumAlg.Components.Gates.ClassicalMask.Allocated.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Allocated.Leaves
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Size
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import Lean.Elab.Tactic.Omega

/-!
# Static size of copied-bit mask correction

The count includes every allocated Boolean cell, every copy and sequential node,
both arms of every correction, the spectator identity and all placement nodes.
The empty width retains the six nodes of the empty copy-and-correction body.
-/

namespace QuantumAlg.Gate.ClassicalMask

open Execution ClassicalWorkspace

noncomputable section

/-- Each native copy and its sequential constructor contribute two nodes. -/
public lemma maskCopies_code_size (gates : GateModel) (oracles : OracleModel)
    (services : ClassicalOracleModel) {ctx : RuntimeCtx .quantum} {width : Nat}
    (inputs : Fin width → CInputRef ctx .bit) (outputs : Fin width → CWriteRef ctx .bit) :
    (copyInputs gates oracles services inputs outputs).size = 2 * width + 1 := by
  induction width with
  | zero => rfl
  | succ width ih =>
      change 1 + 1 +
        (copyInputs gates oracles services (fun index => inputs index.succ)
          (fun index => outputs index.succ)).size = 2 * (width + 1) + 1
      rw [ih]
      omega

/-- The allocated-cell correction includes its spectator identity and two placement nodes. -/
public lemma allocatedCorrection_code_size {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width))
    (distinct : cells.Distinct) (oracles : OracleModel) (operations : ClassicalOpModel)
    (services : ClassicalOracleModel) :
    (allocatedCorrection target cells distinct oracles operations services).size =
      6 * width + 3 := by
  simp only [allocatedCorrection, maskPartition_code_size, allocatedLeaves_length]

/-- The copy range, correction and their sequential and placement nodes all contribute. -/
public lemma paidBody_code_size {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (cells : Cells ctx (copyShapes width))
    (distinct : cells.Distinct) (inputs : Fin width → CInputRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel) :
    (paidBody target cells distinct inputs oracles services).size = 8 * width + 6 := by
  simp only [paidBody, Circuit.circuit_embed_size, Circuit.circuit_seq_size,
    maskCopies_code_size, allocatedCorrection_code_size]
  omega

/-- One workspace node per copied bit completes the exact static size, including width zero. -/
public lemma paidCode_size {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (inputs : Fin width → CInputRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel) :
    (paidCode target inputs oracles services).size = 9 * width + 6 := by
  unfold paidCode withCellsWithQuantumWires
  have size_eq := withCellsWithQuantumWiresFrom_size
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (Transport.id ctx) rfl (copyShapes width) (8 * width + 6)
    (fun cells distinct transport _ _ extension =>
      paidBody (target.underPrefix extension) cells distinct
        (fun index => transport.liftInput (inputs index)) oracles services)
    (by
      intro _inner cells distinct transport _separated _same extension
      exact paidBody_code_size (target.underPrefix extension) cells distinct
        (fun index => transport.liftInput (inputs index)) oracles services)
  calc
    _ = (copyShapes width).length + (8 * width + 6) := size_eq
    _ = 9 * width + 6 := by
      simp only [copyShapes, List.length_ofFn]
      omega

end

end QuantumAlg.Gate.ClassicalMask
