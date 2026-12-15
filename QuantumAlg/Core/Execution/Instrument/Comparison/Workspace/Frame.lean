/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Comparison.Workspace
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Frame

/-! # Compare existing allocation bodies at their typed quantum workspace frame -/

namespace QuantumAlg.Execution.ClassicalWorkspace

open Circuit

noncomputable section

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} (environment : model.Environment)
  (shapes : List CShape)
  (first second : ∀ {inner : RuntimeCtx model.kind},
    QuantumAllocationFrame ctx ctx inner shapes → Circuit model inner inner)

/-- Equality inside each literal frame survives its actual classical allocation and release. -/
lemma withQuantumAllocationFrame_sameStore
    (pointwise : ∀ {inner : RuntimeCtx model.kind} (frame : QuantumAllocationFrame ctx ctx inner
      shapes),
      SameOutcomes environment (left := first frame) (right := second frame) (fun _ => ())
        (fun _ => ())) :
    SameOutcomes environment
      (left := withCellsWithQuantumWires ctx shapes
        (fun cells distinct lift separated wires extension => first ⟨cells, distinct, lift,
          separated, wires, extension⟩))
      (right := withCellsWithQuantumWires ctx shapes
        (fun cells distinct lift separated wires extension => second ⟨cells, distinct, lift,
          separated, wires, extension⟩))
      (fun _ => ()) (fun _ => ()) :=
  withCellsWithQuantumWiresFrom_sameStore (model := model) environment (Transport.id ctx) rfl shapes
    (fun cells distinct lift separated wires extension => first ⟨cells, distinct, lift, separated,
      wires, extension⟩)
    (fun cells distinct lift separated wires extension => second ⟨cells, distinct, lift,
      separated, wires, extension⟩)
    (fun cells distinct lift separated wires extension => pointwise ⟨cells, distinct, lift,
      separated, wires, extension⟩)

end

end QuantumAlg.Execution.ClassicalWorkspace
