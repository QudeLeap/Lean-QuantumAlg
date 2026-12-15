/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Packed
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Readout
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.ResultWidth
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed
import all QuantumAlg.Core.Execution.Measurement.Cells.Frame
import all QuantumAlg.Core.Execution.Store.Read

/-!
# Actual packed writes preserve earlier stored inputs

The measured finite cells and the new packed-result cell are the only writes
in this part of the round. Structural inputs supported on the earlier keys
therefore keep their complete values. Together with the actual output-read
theorem, this identifies the joint observation of earlier data and the newly
measured source outcome. The surrounding retained layout supplies the key
separation; it is not an added endpoint input-state assumption.
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound

open Fixed

noncomputable section

open Execution

variable {ctx : RuntimeCtx .quantum} (m ell width : Nat)
  (sameWires : ctx.quantumWires = (runtimeLayout m ell width).wires)
  (cells : Fin (resultBits m ell width) → CWriteRef ctx (.finite 2))
  (result : CWriteRef ctx (.bits (resultBits m ell width)))

/-- The actual measured writes and packed output retain every structurally separate input. -/
lemma shortDLP_runtimePacked_read_preserved {shape : CShape} (input : CInputRef ctx shape)
    (cellsSeparate : ∀ index, (cells index).key ∉ input.storageKeys)
    (resultSeparate : result.key ∉ input.storageKeys)
    (store : Store ctx) (basis : ctx.register.Index) :
    (packedBasisStore m ell width sameWires cells result store basis).read input =
      store.read input := by
  have separate : ∀ item ∈ readouts m ell width sameWires cells,
      item.output.key ∉ input.storageKeys := by
    intro item present
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp present
    intro member
    exact cellsSeparate index
      ((shortDLP_runtimeReadout_key m ell width sameWires cells index) ▸ member)
  exact (Store.read_applyOp_of_not_mem_storageKeys
    (Circuit.writeMeasurementPath (allowAllocation := true) (gates := AlgorithmGate.model)
      (oracles := .empty)
      (operations := BitWord.model) (classicalOracles := .empty)
      (readouts m ell width sameWires cells) store
      (Circuit.measurementBasisPath (allowAllocation := true) (gates := AlgorithmGate.model)
        (oracles := .empty)
        (operations := BitWord.model) (classicalOracles := .empty)
        (readouts m ell width sameWires cells) basis))
    (packing m ell width cells result) input resultSeparate).trans
    (Circuit.writeMeasurementPath_read_input (allowAllocation := true)
      (gates := AlgorithmGate.model) (oracles := .empty)
      (operations := BitWord.model) (classicalOracles := .empty)
      (readouts m ell width sameWires cells) input separate store _)

/-- The actual joint read combines unchanged earlier data with the source measurement outcome. -/
lemma shortDLP_runtimePacked_joint_read {shape : CShape} (input : CInputRef ctx shape)
    (distinct : Function.Injective (fun index => (cells index).key))
    (cellsSeparate : ∀ index, (cells index).key ∉ input.storageKeys)
    (resultSeparate : result.key ∉ input.storageKeys)
    (store : Store ctx) (basis : ctx.register.Index) :
    (packedBasisStore m ell width sameWires cells result store basis).read
        (.product input (.storage result.toCStorageRef)) =
      CShape.Value.product (store.read input)
        (.bits ((ShortDLP.measurement (registerParameters m ell width)).readout
          (RuntimePlacement.basisEquiv m ell width sameWires basis))) :=
  congrArg₂ CShape.Value.product
    (shortDLP_runtimePacked_read_preserved m ell width sameWires cells result input
      cellsSeparate resultSeparate store basis)
    (shortDLP_runtimePacked_output m ell width sameWires cells result distinct store basis)

end

end QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound
