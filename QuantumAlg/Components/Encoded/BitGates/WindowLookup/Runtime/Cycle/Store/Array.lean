/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Store
import all QuantumAlg.Core.Execution.Store.Ext

/-!
# Complete arrays through a measured query record

Measurement outcomes, masks and feedback cells have scalar shapes. In a
typed context their keys cannot coincide with a fixed-vector array key.
Every actual query record therefore retains every complete array, including
columns read by a later query, without a separate aliasing assumption.
-/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.CycleParameters

noncomputable section

open Execution

private lemma scalar_array_separate {ctx : RuntimeCtx .quantum}
    {shape element : CShape} {length : Nat} (output : CWriteRef ctx shape)
    (array : CStorageRef ctx (.fixedVector length element))
    (different : shape ≠ .fixedVector length element) :
    output.key ∉ (CInputRef.storage array).storageKeys := by
  change output.key ∉ [array.key]
  simp only [List.mem_singleton]
  intro same
  exact different (CStorageRef.storageRef_shape_eq_of_key output.toCStorageRef array same)

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    {wordWidth lowWidth highRemaining : Nat}
    (parameters : CycleParameters encoding ctx wordWidth lowWidth highRemaining)

/-- Every actual outcome retains every complete array, without an aliasing premise. -/
lemma insertedRecord_read_array
    (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    {length : Nat} {element : CShape}
    (observed : CStorageRef ctx (.fixedVector length element)) (store : Store ctx)
    (path : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := .empty)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts parameters.physical parameters.sameWires
        parameters.frame.result parameters.output)).Path) :
    (parameters.insertedRecord body store path).1.read (.storage observed) =
      store.read (.storage observed) := by
  apply parameters.insertedRecord_read_input body (.storage observed)
  · intro index
    exact scalar_array_separate (parameters.output index) observed
      (by intro impossible; cases impossible)
  · exact scalar_array_separate parameters.mask observed (by intro impossible; cases impossible)
  · intro index
    exact scalar_array_separate (parameters.parity index) observed
      (by intro impossible; cases impossible)
  · exact scalar_array_separate parameters.temporary observed
      (by intro impossible; cases impossible)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.CycleParameters
