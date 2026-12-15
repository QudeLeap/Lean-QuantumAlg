/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Storage
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection

/-! # Static size under the static choice of feedback implementation -/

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

/-- Select a paid fold only when its exact setup fits the saved address nodes. -/
lemma selected_size_le :
    (selected (services := services) p bank wires roles different results separate body).size ≤
      width + 3 + fixedPartSize width lowWidth highRemaining p.height + body.size := by
  match width with
  | 0 | 1 | 2 =>
    exact scoped_size_le (services := services) p bank wires roles different results separate body
  | extra + 3 =>
    by_cases ok : WordPhase.affordable extra lowWidth highRemaining = true
    · rw [selected_branch, ite_eq_left ok]
      exact query_size (services := services) p bank wires roles different results separate body ok
    · rw [selected_branch, ite_eq_right ok]
      exact scoped_size_le (services := services) p bank wires roles different results separate body

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word
