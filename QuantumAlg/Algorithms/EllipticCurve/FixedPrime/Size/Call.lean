/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Control
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Phase
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Code
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Native.Stored

/-! # Count the actual measured division and multiplication around each unchanged native child -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call

open Execution EncodedBit

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {capacity : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {allowAllocation : Bool}
  (layout : Layout encoding capacity ctx) (children : FixedChildren ctx services allowAllocation)
  (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)

private lemma division_static_size :
    (code layout children stream width bounded .division).size =
      5 + (controlled layout stream width bounded .temporary children.normalForward).size +
        (children.save .division).size +
        (reset (services := services) layout (allowAllocation := allowAllocation)).size +
        (controlled layout stream width bounded .temporary children.reusedBackward).size +
        (phase layout children .division).size +
        (swap (services := services) layout (allowAllocation := allowAllocation)).size := by
  simp only [code, beforeReset, tail, divisionTail, Circuit.circuit_seq_size]
  omega

private lemma multiplication_static_size :
    (code layout children stream width bounded .multiplication).size =
      5 + (children.save .multiplication).size +
        (reset (services := services) layout (allowAllocation := allowAllocation)).size +
        (controlled layout stream width bounded .normal children.reusedForward).size +
        (phase layout children .multiplication).size +
        (controlled layout stream width bounded .normal children.reusedBackward).size +
        (swap (services := services) layout (allowAllocation := allowAllocation)).size := by
  simp only [code, beforeReset, tail, multiplicationTail, Circuit.circuit_seq_size]
  omega

private lemma controlled_static_size (mode : Control.Mode)
    (body : Circuit (Control.model services) ctx ctx allowAllocation) :
    (controlled layout stream width bounded mode body).size =
      2 + (Control.native capacity layout.window (Control.before capacity stream width bounded mode)
        (services := services) (allowAllocation := allowAllocation)).size +
        body.size +
        (Control.native capacity layout.window (Control.after capacity stream width bounded mode)
          (services := services) (allowAllocation := allowAllocation)).size := by
  simp only [controlled, Control.code, Circuit.circuit_seq_size]
  omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call

/-! # Count the actual placement nodes around the fixed native sparse arithmetic -/

namespace
  QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Parameters

open Execution EncodedBit

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Sparse.Parameters params capacity ctx) {services : ClassicalOracleModel}

private lemma native_static_size
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Window.encoding capacity).width).toQuantum) :
    (physical.native (services := services) body).size = 2 + body.size := by
  simp only [native, MeasuredUncompute.Recompute.Hybrid.Native.native, StoredPhase.nativeAt,
    Circuit.circuit_unitary_size, unitaryOfEqualWires_size]
  omega

private lemma window_suffix_static_size {gates : GateModel} {oracles : OracleModel}
    (capacity : Nat) (body : UnitaryCircuit gates oracles
      (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum) :
    (Window.suffixProgram capacity body).size = 1 + body.size :=
  UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size (15 + Window.extraWidth capacity) body

private lemma sparse_children_static_size (kind : Kind) :
    let chosen := physical.children (services := services)
    chosen.normalForward.size = 2 + physical.normalProgram.size ∧
      chosen.reusedForward.size = 2 + physical.forwardProgram.size ∧
      chosen.reusedBackward.size = 2 + physical.backwardProgram.size ∧
      (chosen.save kind).size = 2 + (physical.saveProgram kind).size ∧
      (chosen.phaseForward kind).size = 2 + (physical.phaseProgram kind).size ∧
      (chosen.phaseReverse kind).size = 2 + (physical.phaseReverseProgram kind).size := by
  simp only [children, native_static_size, and_self]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Parameters

/-! # Decompose each actual sparse call into fixed native syntax and measured feedback -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call

open Execution EncodedBit

noncomputable section

private lemma transfer_word_static_bound (width : Nat) (bounded : width ≤ 15) :
    Control.transferWordLength width ≤ 137 := by
  by_cases enough : 5 ≤ width + 1
  · rw [Control.transferWordLength, Word.OneDirtyLayout.gateCount_of_five_le enough]
    omega
  · have small : width = 0 ∨ width = 1 ∨ width = 2 ∨ width = 3 := by omega
    rcases small with rfl | rfl | rfl | rfl
    all_goals decide

private lemma swap_static_size {Data : Type} {encoding : BinaryLabelEncoding Data}
    {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    {allocation : Bool} (layout : Layout encoding capacity ctx) :
    (swap (services := services) layout allocation).size = 2 + (Swap.windowProgram capacity).size :=
      by
  simp only [swap, Control.native, Circuit.circuit_unitary_size, Control.placed_transfer_size]
  omega

private lemma phase_static_size {Data : Type} {encoding : BinaryLabelEncoding Data}
    {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    {allocation : Bool} (layout : Layout encoding capacity ctx)
    (children : FixedChildren ctx services allocation) (kind : Kind) :
    (phase layout children kind).size =
      23 + 22 * capacity + (children.phaseForward kind).size + (children.phaseReverse kind).size :=
        by
  rw [phase, MeasuredUncompute.Recompute.Hybrid.measured_hybrid_static_size]

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Sparse.Parameters params capacity ctx) {services : ClassicalOracleModel}

private lemma sparse_division_static_size :
    (physical.code (services := services) .division).size =
      77 + 32 * capacity + 8 * Control.transferWordLength physical.width +
        physical.normalProgram.size + physical.backwardProgram.size +
        (physical.saveProgram .division).size + (physical.phaseProgram .division).size +
        (physical.phaseReverseProgram .division).size + (Swap.windowProgram capacity).size := by
  rw [Sparse.Parameters.code, division_static_size]
  simp only
    [controlled, Control.controlled_transfer_body_size, reset_static_size, phase_static_size,
    swap_static_size, Sparse.Parameters.children, Sparse.Parameters.native_static_size]
  omega

private lemma sparse_multiplication_static_size :
    (physical.code (services := services) .multiplication).size =
      69 + 32 * capacity + 8 * Control.transferWordLength physical.width +
        physical.forwardProgram.size + physical.backwardProgram.size +
        (physical.saveProgram .multiplication).size + (physical.phaseProgram .multiplication).size +
        (physical.phaseReverseProgram .multiplication).size + (Swap.windowProgram capacity).size :=
          by
  rw [Sparse.Parameters.code, multiplication_static_size]
  simp only
    [controlled, Control.controlled_transfer_body_size, reset_static_size, phase_static_size,
    swap_static_size, Sparse.Parameters.children, Sparse.Parameters.native_static_size]
  omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call
