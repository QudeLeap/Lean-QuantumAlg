/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Resources
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.ClassicalPool

/-! # Paid classical coordinates of the actual retained stream -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream

open Execution Execution.Instrument
open MAU.Addition.Gidney.Measured.Runtime.Reduction
open MAU.Exponentiation.Gidney.Measured.Runtime

noncomputable section

/-- Sum each actual chronological opportunity at its original reversed exponent. -/
def suffixClassicalBudget (width bits : Nat) : Nat → Nat → ResourcePool model
  | 0, _ => 0
  | remaining + 1, position =>
      Power.powerClassicalBudget (oracles := .empty) (services := .empty) width
        (bits - (position + 1)) + suffixClassicalBudget width bits remaining (position + 1)

/-- An original fixed stage family contributes the exact coordinates of its actual returned path. -/
lemma suffix_classicalLedger_of {ctx : RuntimeCtx .quantum} {bits : Nat}
    (width : Nat) (stage : Fin bits → Circuit model ctx ctx)
    (environment : model.Environment)
    (instrument : ∀ index, RecordedInstrument.Packed (stage index) environment)
    (paid : ∀ index,
      let chosen := instrument index
      letI : Fintype chosen.1 := chosen.2.1
      ∀ original outcome, classicalLedger
        ((stage index).eventTrace (chosen.2.2.record original outcome).2) ≤
          Power.powerClassicalBudget (oracles := .empty) (services := .empty) width
            index.rev.val) :
    ∀ remaining position (fitted : position + remaining ≤ bits),
      let code := suffixOf stage remaining position fitted
      let chosen := suffixActualOf stage environment instrument remaining position fitted
      letI : Fintype chosen.1 := chosen.2.1
      ∀ original outcome, classicalLedger (code.eventTrace
        (chosen.2.2.record original outcome).2) ≤
          suffixClassicalBudget width bits remaining position := by
  intro remaining
  induction remaining with
  | zero => intros; exact le_rfl
  | succ remaining earlier =>
      intro position fitted code chosen original outcome
      let current : Fin bits := ⟨position, by omega⟩
      let head := instrument current
      let tailFit : position + 1 + remaining ≤ bits := by omega
      let tail := suffixActualOf stage environment instrument remaining (position + 1) tailFit
      let : Fintype head.1 := head.2.1
      let : Fintype tail.1 := tail.2.1
      let first := head.2.2.record original outcome.1
      let last := tail.2.2.record first.1 outcome.2
      have front := paid current original outcome.1
      have back := earlier (position + 1) tailFit first.1 outcome.2
      change classicalLedger ((stage current).eventTrace first.2 ++
        (suffixOf stage remaining (position + 1) tailFit).eventTrace last.2) ≤ _
      rw [classicalLedger_append, suffixClassicalBudget]
      have reversed : current.rev.val = bits - (position + 1) := by
        simp only [current, Fin.val_rev]
      rw [← reversed]
      exact add_le_add front back

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)
  (base : CInputRef caller (.unsignedWord width))
  (modulus : CInputRef caller (.unsignedWord (width + 1)))
  (environment : model.Environment)

/-- On the original first precision, actual sampled records pay their full native classical pool. -/
lemma program_classicalLedger_le :
    let chosen := actual caller noQuantum m ell width base modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, classicalLedger
      ((program caller noQuantum m ell width base modulus).eventTrace
        (chosen.2.2.record original outcome).2) ≤
          suffixClassicalBudget width (ell + m) (ell + m) 0 :=
  suffix_classicalLedger_of width _ environment
    (fun index => resourceStageRecord caller noQuantum m ell width base modulus index environment)
    (fun index => Stage.program_classicalLedger_le caller noQuantum m ell width true
      (firstCell caller noQuantum m ell width) (input caller noQuantum m ell width base)
      (input caller noQuantum m ell width modulus) index environment)
    (ell + m) 0 (by omega)

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream
