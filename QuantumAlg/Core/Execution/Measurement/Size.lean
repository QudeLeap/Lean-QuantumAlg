/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Circuit.Size
public import QuantumAlg.Core.Execution.Measurement.Cells
public import QuantumAlg.Core.Execution.Measurement.Sequence
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Measurement.Cells
import all QuantumAlg.Core.Execution.Measurement.Sequence

/-! # Static size of retained measurement cells and chronological readout -/

namespace QuantumAlg.Execution.MeasurementCells

/-- Every allocation contributes one retain and one sequential node. -/
public lemma allocate_size {model : ExecutionModel} (ctx : RuntimeCtx model.kind)
    (dimension : ℕ+) (count : Nat) :
    (allocate (model := model) ctx dimension count).size = 2 * count + 1 := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [allocate, Circuit.circuit_seq_size, ih, Circuit.circuit_retain_size]
      omega

end QuantumAlg.Execution.MeasurementCells

namespace QuantumAlg.Circuit

/-- Every chronological measurement contributes one measurement and one sequential node. -/
public lemma measurementSequence_size {allowAllocation : Bool} {gates : GateModel}
    {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum} (readouts : List (ZReadout ctx)) :
    (measurementSequence (allowAllocation := allowAllocation) (gates := gates) (oracles := oracles)
      (operations := operations) (classicalOracles := services) readouts).size =
      2 * readouts.length + 1 := by
  induction readouts with
  | nil => rfl
  | cons head rest ih =>
      rw [measurementSequence, circuit_seq_size, circuit_measureZ_size, ih, List.length_cons]
      omega

end QuantumAlg.Circuit
