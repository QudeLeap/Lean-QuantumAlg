/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Resources
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.QuantumIO
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Cycle.StaticCnotLimit
import Mathlib.Tactic.Ring

/-! # The fixed physical children retain the original closed gate allowances -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution

noncomputable section

private def cycleGateLimit (width high low : Nat) : AlgorithmGate.Coordinate → Nat
  | .toffoli => (2 * 2 ^ (high + low + 1) - 4) +
      (2 * (2 ^ low - 1) + (2 * 2 ^ (high + 1) - 4))
  | .cnot => staticCycleCnotLimit width high low
  | .singleQubit => (2 * 2 ^ (high + low + 1) - 2) +
      (2 * width + 2 + (4 * 2 ^ (high + 1) - 2))

private lemma cnot_phase_count (rows columns : Nat) (rowsPositive : 0 < rows)
    (columnsPositive : 0 < columns) :
    2 * (rows - 1 + rows * (2 * columns - 1)) = 4 * (rows * columns) - 2 := by
  have covered : rows ≤ rows * columns := Nat.le_mul_of_pos_right rows columnsPositive
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have distributive : rows * (2 * columns) = 2 * (rows * columns) := by ring
  rw [distributive]
  omega

/-- Charge the complete native tree, including two top-bit flips and both unary stages. -/
lemma scoped_cycle_gate_limit (services : ClassicalOracleModel) (width high low : Nat)
    (focus : AlgorithmGate.Coordinate) :
    FixedLookup.gateLimit (high + low) width focus +
      unlookupGateLimit (wordWidth := width) (lowWidth := low) (highRemaining := high)
        (services := services) focus = cycleGateLimit width high low focus := by
  have parity : ResourcePool.count (model := Model (services := services)) (.gate focus)
      (RuntimeRow.parityEnvelope services width) = 0 :=
    FixedUnlookup.parity_count_zero (.gate (model := Model (services := services)) focus)
      (fun _ impossible => nomatch impossible) width
  unfold FixedLookup.gateLimit FixedLookup.halfLimit MaskControlled.controlledGateLimit
    unlookupGateLimit RuntimeUnlookup.restorationEnvelope RuntimeUnlookup.unaryEnvelope
    RuntimeUnlookup.phaseEnvelope RuntimeUnlookup.halfEnvelope RuntimeRow.rowEnvelope
    SelectorFrame.hybridForkEnvelope
  simp only [ResourcePool.count_add, ResourcePool.count_nsmul, AlgorithmGate.count_gateEnvelope,
    parity,
    ResourcePool.count_singleton, Nat.mul_zero, Nat.zero_add]
  have front : 0 < (2 : Nat) ^ (high + low) := Nat.two_pow_pos _
  have upper : 0 < (2 : Nat) ^ high := Nat.two_pow_pos _
  have lower : 0 < (2 : Nat) ^ low := Nat.two_pow_pos _
  cases focus
  · simp [cycleGateLimit, Resource.Event.gate.injEq, pow_succ]
    omega
  · have count := cnot_phase_count (2 ^ high) (2 ^ low) upper lower
    have product : 2 * (2 ^ high * (2 * 2 ^ low)) = 4 * (2 ^ high * 2 ^ low) := by ring
    simp only [cycleGateLimit, staticCycleCnotLimit, Resource.Event.gate.injEq, pow_succ,
      Nat.mul_assoc, mul_one, ↓reduceIte, Bool.false_eq_true, reduceCtorEq, and_self, and_false,
      add_zero, mul_zero, zero_add]
    rw [product]
    omega
  · simp [cycleGateLimit, Resource.Event.gate.injEq, pow_succ]
    omega

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
