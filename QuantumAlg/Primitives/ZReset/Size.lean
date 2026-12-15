/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.ZReset.Circuit
public import QuantumAlg.Components.QuditShift.Qubit
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.ZReset.Circuit
import all QuantumAlg.Components.Gates.Construction
import all QuantumAlg.Components.QuditShift.Qubit
import all QuantumAlg.Components.QuditShift.Reset.Circuit
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Execution.Selected.FiniteUnitary
import QuantumAlg.Core.Execution.Circuit.Switch.Size
import all QuantumAlg.Core.Execution.Circuit.Size
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Static size of measurement and every stored correction

The finite result selects one correction during execution, while the syntax
retains all correction words. Its independent bound charges every word and
every stored selection node, including the sole arm at dimension one.
-/

namespace QuantumAlg.ZReset

open scoped BigOperators

noncomputable section

variable {gates : GateModel} {oracles : OracleModel} {ctx : RuntimeCtx .quantum}
  {operations : ClassicalOpModel} {services : ClassicalOracleModel} {allowAllocation : Bool}

/-- A measurement and all complete correction words of the same stored reset. -/
public lemma zReset_circuit_size (wire : Fin ctx.systemCount)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire wire).dimension))
    (realizations : QuditShift.Realizations gates oracles ctx.quantumLayout wire) :
    (circuit wire output realizations operations services allowAllocation).size =
      ((ctx.quantumLayout.wire wire).dimension : Nat) + 1 +
        ∑ value, (1 + (realizations (-value)).circuit.size) := by
  let arms (value : Fin (ctx.quantumLayout.wire wire).dimension) :
      Circuit (.quantum gates oracles operations services) ctx ctx allowAllocation :=
    .unitary (realizations (-value)).circuit
  change 2 + (Circuit.switch (.storage output.toCStorageRef) arms).size = _
  rw [Circuit.switch_size]
  change 2 + (((ctx.quantumLayout.wire wire).dimension : Nat) - 1 +
        ∑ value, (1 + (realizations (-value)).circuit.size)) = _
  let dimension := (ctx.quantumLayout.wire wire).dimension
  let words := ∑ value : Fin dimension, (1 + (realizations (-value)).circuit.size)
  have comparisons : (dimension : Nat) - 1 + 1 = dimension :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt dimension.property)
  change 2 + ((dimension : Nat) - 1 + words) = (dimension : Nat) + 1 + words
  calc
    _ = ((dimension : Nat) - 1 + 1) + 1 + words := by omega
    _ = _ := by rw [comparisons]

/-- One measurement and the full finite correction tree obey the supplied word-size bound. -/
public lemma circuit_size_le (wire : Fin ctx.systemCount)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire wire).dimension))
    (realizations : QuditShift.Realizations gates oracles ctx.quantumLayout wire)
    (correctionSize : Nat)
    (bounded : ∀ amount, (realizations amount).circuit.size ≤ correctionSize) :
    (circuit wire output realizations operations services allowAllocation).size ≤
      (ctx.quantumLayout.wire wire).dimension * (correctionSize + 2) + 1 := by
  rw [zReset_circuit_size]
  let dimension := (ctx.quantumLayout.wire wire).dimension
  calc
    _ ≤ (dimension : Nat) + 1 + ∑ _value : Fin dimension, (1 + correctionSize) :=
      Nat.add_le_add_left (Finset.sum_le_sum fun value _ =>
        Nat.add_le_add_left (bounded (-value)) 1) _
    _ = (dimension : Nat) * (correctionSize + 2) + 1 := by
      simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_add,
        Nat.mul_one, Nat.mul_two]
      omega

private lemma qubit_correction_size (wire : Fin ctx.systemCount)
    (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (amount : Fin (ctx.quantumLayout.wire wire).dimension) :
    (QuditShift.qubitRealizations ctx.quantumLayout wire qubit oracles amount).circuit.size =
      1 := by
  change (QuditShift.qubitShiftCircuit ctx.quantumLayout wire qubit oracles amount).size = 1
  unfold QuditShift.qubitShiftCircuit
  split
  · exact UnitaryCircuit.unitaryCircuit_identity_size _ _ _
  · exact UnitaryCircuit.unitaryCircuit_ofLeaf_size _

/-- A qubit reset stores a measurement, both identity and X words, and
the comparison that selects between their complete execution nodes. -/
public lemma qubit_circuit_size (wire : Fin ctx.systemCount)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire wire).dimension))
    (qubit : (ctx.quantumLayout.wire wire).dimension = 2) :
    (circuit wire output (QuditShift.qubitRealizations ctx.quantumLayout wire qubit oracles)
      operations services allowAllocation).size = 7 := by
  rw [zReset_circuit_size]
  simp only [qubit_correction_size, Finset.sum_const, Finset.card_fin, smul_eq_mul, qubit]
  rfl

end

end QuantumAlg.ZReset
