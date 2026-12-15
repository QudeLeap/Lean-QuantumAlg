/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.EventLimits
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Limits

/-! # Closed bounds on every physical query, independent of store and path -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word

open Execution ClassicalWorkspace Gate.ClassicalMask RuntimeParity.Word

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {width lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (p : CycleParameters encoding ctx width lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wires : p.physical.toQuantum.wires = bank.layout.wires)
  (roles : ∀ i, (p.parity i).role = .workspace)
  (different : Function.Injective (fun i => (p.parity i).key))
  (results : Function.Injective (fun i => (p.output i).key))
  (separate : ∀ i, (p.output i).key ≠ p.mask.key)

variable (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)

/-- The gate budget depends only on the two address widths and the supplied pure action. -/
lemma selected_cycle_gates (focus : AlgorithmGate.Coordinate)
    (path : (selected (services := services) p bank wires roles different results separate
      body).Path) :
    ResourcePool.count (model := Model (services := services)) (.gate focus)
      ((selected p bank wires roles different results separate body).resourcePool path) ≤
      cycleGateLimit width highRemaining lowWidth focus +
        ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate focus)
          body.eventCost := by
  refine (selected_gateCount_le p bank wires roles different results separate body
    focus path).trans_eq ?_
  rw [Nat.add_comm (ResourcePool.count _ _), ← Nat.add_assoc, scoped_cycle_gate_limit,
    UnitaryCircuit.unitaryCircuit_event_count_classical_context]

def selectedBudget (width low high : Nat) : ResourcePool (Model (services := .empty)) :=
  match width with
  | extra + 3 =>
    if WordPhase.affordable extra low high then queryEventBudget extra low high
    else FixedInsertion.queryEventBudget (extra + 3) low high
  | small => FixedInsertion.queryEventBudget small low high

/-- No measured outcome or successful path is assumed in either branch. -/
lemma selected_nonGatePool_le :
    ∀ path : (selected (services := .empty) p bank wires roles different results separate
      body).Path,
    AlgorithmGate.nonGateEnvelope
      ((selected p bank wires roles different results separate body).resourcePool path) ≤
      AlgorithmGate.nonGateEnvelope (selectedBudget width lowWidth highRemaining) := by
  match width with
  | 0 | 1 | 2 => exact scoped_nonGatePool_le p bank wires roles different results separate body
  | extra + 3 =>
    rw [selected_branch, selectedBudget]
    by_cases ok : WordPhase.affordable extra lowWidth highRemaining = true
    · rw [ite_eq_left ok, ite_eq_left ok]
      exact query_nonGatePool_le p bank wires roles different results separate body
    · rw [ite_eq_right ok, ite_eq_right ok]
      exact scoped_nonGatePool_le p bank wires roles different results separate body

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word
