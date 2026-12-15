/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Core.Execution.Circuit.Size.Range
import all QuantumAlg.Core.Execution.Circuit.Switch.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Components.QuditShift.Qubit
import all QuantumAlg.Components.QuditShift.Reset.Circuit

/-! # Static size of all bank-reset corrections and the checked output pack -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit

private lemma qubit_shift_size {count : Nat} (layout : QuantumLayout count) (wire : Fin count)
    (binary : (layout.wire wire).dimension = 2) (oracles : OracleModel)
    (amount : Fin (layout.wire wire).dimension) :
    (QuditShift.qubitShiftCircuit layout wire binary oracles amount).size = 1 := by
  unfold QuditShift.qubitShiftCircuit
  split <;> rfl

private lemma binary_switch_static_size_le {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {dimension : ℕ+} {allocate : Bool} (binary : dimension = 2)
    (input : CInputRef ctx (.finite dimension))
    (arms : Fin dimension → Circuit model ctx ctx allocate)
    (each : ∀ index, (arms index).size ≤ 2) :
    (Circuit.switch input arms).size ≤ 5 := by
  cases binary
  exact Circuit.switch_size_le input arms 2 each

private lemma qubit_reset_size_le {ctx : RuntimeCtx .quantum}
    (wire : Fin ctx.systemCount) (binary : (ctx.quantumLayout.wire wire).dimension = 2)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire wire).dimension))
    (services : ClassicalOracleModel) :
    (QuditShift.resetCircuit wire output
      (QuditShift.qubitRealizations _ _ binary .empty) BitWord.model services false).size ≤ 7 := by
  let model := StoredWordInput.model services
  let arms : Fin (ctx.quantumLayout.wire wire).dimension → Circuit model ctx ctx false :=
    fun outcome => .unitary
      (QuditShift.qubitShiftCircuit ctx.quantumLayout wire binary .empty (-outcome))
  have cap := binary_switch_static_size_le binary (CInputRef.storage output.toCStorageRef) arms (by
    intro amount
    exact (congrArg (1 + ·) (qubit_shift_size ctx.quantumLayout wire binary .empty (-amount))).le)
  change 1 + 1 + (Circuit.switch (CInputRef.storage output.toCStorageRef) arms).size ≤ 7
  omega

private lemma full_bank_static_size_le {ctx : RuntimeCtx .quantum} {count : Nat}
    (physical : QubitLayout count) (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (result : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel) :
    (fullBankReset physical same result services).size ≤ 2 + 8 * ctx.systemCount := by
  let body (wire : Fin ctx.systemCount) : Circuit (StoredWordInput.model services) ctx ctx false :=
    QuditShift.resetCircuit wire
      (QubitReadouts.outputAt _ (fullReset_qubit physical same wire) result)
      (QuditShift.qubitRealizations _ _ (fullReset_qubit physical same wire) .empty)
      BitWord.model services false
  have all := Circuit.forRange_size_le ctx.systemCount 7 body (fun wire =>
    qubit_reset_size_le wire (fullReset_qubit physical same wire) _ services)
  change 1 + (Circuit.forRange ctx.systemCount body).size ≤ _
  exact (Nat.add_le_add_left all 1).trans_eq (by omega)

private lemma checked_output_static_size {ctx : RuntimeCtx .quantum} {w scalarWidth : Nat}
    (services : ClassicalOracleModel)
    (ports : Arithmetic.Point.Window.Sampling.VerificationPorts ctx w scalarWidth) :
    (packCheckedOutput services ports).size = 3 := rfl

private lemma cleanup_pack_static_size_le {ctx : RuntimeCtx .quantum}
    {w scalarWidth count : Nat} (services : ClassicalOracleModel)
    (physical : QubitLayout count) (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (result : CWriteRef ctx (.finite 2)) (ports : VerificationPorts ctx w scalarWidth) :
    ((fullBankReset physical same result services).seq
      (packCheckedOutput services ports)).size ≤ 6 + 8 * ctx.systemCount := by
  rw [Circuit.circuit_seq_size, checked_output_static_size]
  have reset := full_bank_static_size_le physical same result services
  omega

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
