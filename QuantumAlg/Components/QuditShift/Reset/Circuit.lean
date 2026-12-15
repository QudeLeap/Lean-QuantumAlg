/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.QuditShift.Realization
public import QuantumAlg.Core.Execution.Circuit
public import QuantumAlg.Core.Execution.Selected.FiniteUnitary
import all QuantumAlg.Components.QuditShift.Realization
import all QuantumAlg.Core.Execution.Context.Layout

/-!
# Actual measurement and stored-result correction on one wire

The circuit measures the selected physical wire into an existing finite
classical cell, reads that actual cell, and executes a supplied realization of
its negative shift in the selected model. Both operations use the same complete
live context. No quantum system is released and no fresh storage is allocated. State and resource
theorems are derived separately from this instruction sequence.
An arbitrary surrounding classical service grant is carried through unchanged;
the reset invokes neither a classical service nor an arithmetic operation.
-/

namespace QuantumAlg.QuditShift

noncomputable section

variable {services : ClassicalOracleModel}

variable {gates : GateModel} {oracles : OracleModel} {ctx : RuntimeCtx .quantum}

private instance circuitDimensionNeZero (dimension : ℕ+) : NeZero (dimension : ℕ) :=
  ⟨Nat.ne_of_gt dimension.property⟩

/-- Measure, store the result, then read it to select the actual correcting gate. -/
@[expose, implicit_reducible]
public def resetCircuit (wire : Fin ctx.systemCount)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire wire).dimension))
    (realizations : Realizations gates oracles ctx.quantumLayout wire)
    (operations : ClassicalOpModel := .empty)
    (services : ClassicalOracleModel := .empty)
    (allowAllocation : Bool := true) :
    Circuit (.quantum gates oracles operations services) ctx ctx allowAllocation :=
  (Circuit.measureZ (classicalOracles := services) (operations := operations) wire output).seq
    (Circuit.finiteSelectedUnitary (.storage output.toCStorageRef) (fun value =>
      (realizations (-value)).circuit))

/-- The full correction path retains its nominal finite arm independently of the measurement. -/
public def resetCircuitSelected {allowAllocation : Bool} (wire : Fin ctx.systemCount)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire wire).dimension))
    (realizations : Realizations gates oracles ctx.quantumLayout wire)
    (operations : ClassicalOpModel := .empty) (services : ClassicalOracleModel := .empty)
    (path : (resetCircuit wire output realizations operations services allowAllocation).Path) :
    Fin (ctx.quantumLayout.wire wire).dimension :=
  Circuit.finiteSelectedValue (.storage output.toCStorageRef)
    (fun value => (realizations (-value)).circuit) path.2

/-- Actual execution records the observed value and its complete stored correction path. -/
public def resetCircuitPath {allowAllocation : Bool} (wire : Fin ctx.systemCount)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire wire).dimension))
    (realizations : Realizations gates oracles ctx.quantumLayout wire)
    (value : Fin (ctx.quantumLayout.wire wire).dimension)
    (operations : ClassicalOpModel := .empty) (services : ClassicalOracleModel := .empty) :
    (resetCircuit wire output realizations operations services allowAllocation).Path :=
  (value, Circuit.finiteSelectedPath (.storage output.toCStorageRef)
    (fun selected => (realizations (-selected)).circuit) value)

end

end QuantumAlg.QuditShift
