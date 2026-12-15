/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed
public import QuantumAlg.Algorithms.OrderFinding.Native.Size
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Measurement.Cells
import all QuantumAlg.Core.Execution.Measurement.Sequence

/-!
# Complete syntax allowance for the actual framed source sampler

Fresh preparation, physical unitary embedding, the whole native source word,
every actual retained measurement cell, all Z writes and real packing are
counted. The caller frame contributes no hidden data-dependent program member.
-/

namespace QuantumAlg.OrderFinding.Sampling.Native.Framed

open Execution

noncomputable section

private lemma allocate_size {model : ExecutionModel}
    (ctx : RuntimeCtx model.kind) (dimension : ℕ+) (count : Nat) :
    (MeasurementCells.allocate (model := model) ctx dimension count).size = 2 * count + 1 := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [MeasurementCells.allocate, Circuit.circuit_seq_size, ih,
        Circuit.circuit_retain_size]
      omega

private lemma measurement_size {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum} (readouts : List (ZReadout ctx)) :
    (Circuit.measurementSequence (allowAllocation := true) (gates := gates) (oracles := oracles)
      (operations := operations) (classicalOracles := services) readouts).size =
        2 * readouts.length + 1 := by
  induction readouts with
  | nil => rfl
  | cons head rest ih =>
      rw [Circuit.measurementSequence, Circuit.circuit_seq_size,
        Circuit.circuit_measureZ_size, ih, List.length_cons]
      omega

/-- Independent complete sampler allowance, including the full internal native expansion. -/
public def codeSize (t : Nat) : Nat := OrderFinding.Native.codeSize t + 4 * t + 12

/-- All actual preparation, unitary, retained-cell and measurement syntax fits this budget. -/
public lemma code_size_le (ctx : RuntimeCtx .quantum) (noQuantum : ctx.quantumWires = [])
    (t width : Nat) : (code ctx noQuantum t width).size ≤ codeSize t := by
  have program : (nativeProgram ctx noQuantum t width).size ≤
      1 + OrderFinding.Native.codeSize t := by
    rw [nativeProgram, Execution.unitaryOfEqualWires_size]
    exact Nat.add_le_add_left (OrderFinding.Native.circuit_size_le t width) 1
  have allocated := allocate_size (model := model t width)
    (resultContext ctx noQuantum t width) 2 t
  simp only [code, beforeMeasurement, readoutCode, allocationCode,
    Circuit.circuit_seq_size, Circuit.circuit_unitary_size, Circuit.circuit_retain_size,
    measurement_size, readouts, List.length_ofFn, Circuit.circuit_classical_size]
  change 1 + (1 + 1 + (1 + (1 + (nativeProgram ctx noQuantum t width).size) +
      (1 + 1 + (MeasurementCells.allocate (model := model t width)
        (resultContext ctx noQuantum t width) 2 t).size))) + (1 + (2 * t + 1) + 1) ≤
    OrderFinding.Native.codeSize t + 4 * t + 12
  omega

end

end QuantumAlg.OrderFinding.Sampling.Native.Framed
