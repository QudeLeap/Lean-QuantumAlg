/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.QuantumIO
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection

/-! # Common quantum bounds under the static choice of feedback implementation -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word

open Execution ClassicalWorkspace Gate.ClassicalMask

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

lemma selected_gateCount_le (focus : AlgorithmGate.Coordinate) :
    ∀ path : (selected (services := services) p bank wires roles different results separate
      body).Path,
      ResourcePool.count (model := Model (services := services)) (.gate focus)
        ((selected p bank wires roles different results separate body).resourcePool path) ≤
        FixedLookup.gateLimit (highRemaining + lowWidth) width focus +
          (ResourcePool.count (model := Model (services := services)) (.gate focus)
            (body.eventCost BitWord.model services) +
            unlookupGateLimit (wordWidth := width) (lowWidth := lowWidth)
              (highRemaining := highRemaining) (services := services) focus) := by
  match width with
  | 0 | 1 | 2 =>
    exact scoped_gateCount_le (services := services) p bank wires roles different results
      separate body focus
  | extra + 3 =>
    by_cases ok : WordPhase.affordable extra lowWidth highRemaining = true
    · rw [selected_branch, ite_eq_left ok]
      exact fun path => query_gates p bank wires roles different results separate body path focus
    · rw [selected_branch, ite_eq_right ok]
      exact scoped_gateCount_le (services := services) p bank wires roles different results
        separate body focus

lemma selected_quantumTime_le :
    ∀ path : (selected (services := services) p bank wires roles different results separate
      body).Path,
      (selected p bank wires roles different results separate body).quantumTime path ≤
        loadTime (highRemaining + lowWidth) p.height +
          (body.evaluatedEventDepth Resource.Event.quantumDuration +
            unlookupTime highRemaining lowWidth) := by
  match width with
  | 0 | 1 | 2 =>
    exact scoped_quantumTime_le (services := services) p bank wires roles different results
      separate body
  | extra + 3 =>
    by_cases ok : WordPhase.affordable extra lowWidth highRemaining = true
    · rw [selected_branch, ite_eq_left ok]
      exact query_time p bank wires roles different results separate body
    · rw [selected_branch, ite_eq_right ok]
      exact scoped_quantumTime_le (services := services) p bank wires roles different results
        separate body

lemma selected_nongate_count (event : Resource.Event (Model (services := services)))
    (noGate : ∀ coordinate, event ≠ .gate coordinate)
    (other : ∀ coordinate, event ≠ .classicalOperation coordinate) :
    ∀ path : (selected (services := services) p bank wires roles different results separate
      body).Path,
      ResourcePool.count event
        ((selected p bank wires roles different results separate body).resourcePool path) =
        if (.measurement (2 : ℕ+) : Resource.Event (Model (services := services))) = event then
          width else 0 := by
  match width with
  | 0 | 1 | 2 =>
    exact scoped_nongate_count (services := services) p bank wires roles different results
      separate event noGate other body
  | extra + 3 =>
    by_cases ok : WordPhase.affordable extra lowWidth highRemaining = true
    · rw [selected_branch, ite_eq_left ok]
      exact fun path =>
        query_other p bank wires roles different results separate body path event noGate other
    · rw [selected_branch, ite_eq_right ok]
      exact scoped_nongate_count (services := services) p bank wires roles different results
        separate event noGate other body

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word
