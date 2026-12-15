/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.StageResources

/-! # Native event cardinality of the measured two-stream member -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

open Execution ShortDLP.CompiledMAU.Recycling.Measured

noncomputable section

/-- Both fixed phase streams and the paid target inverse contribute to the same path count. -/
def programEventCountBound (m ell width : Nat) : Nat :=
  Stream.sumBound (Stream.stageCountBound width (ell + m)) (ell + m) 0 +
    (30 * width + 74 + Stream.sumBound (Stream.stageCountBound width ell) ell 0)

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat) (modulus : CInputRef caller (.unsignedWord (width + 1)))

/-- Every actual second-stream stage pays its original reversed public exponent index. -/
lemma second_suffix_count (remaining position : Nat) (bounded : position + remaining ≤ ell)
    (path : (Stream.suffixOf (secondStage caller noQuantum m ell width modulus)
      remaining position bounded).Path) :
    ((Stream.suffixOf (secondStage caller noQuantum m ell width modulus)
      remaining position bounded).eventTrace path).length ≤
      Stream.sumBound (Stream.stageCountBound width ell) remaining position := by
  induction remaining generalizing position with
  | zero => exact le_rfl
  | succ remaining earlier =>
      let index : Fin ell := ⟨position, by omega⟩
      have paid := Stage.programIn_count caller noQuantum m ell width
        (Inputs.extension (width := width)) true (secondCell caller noQuantum m ell width)
        (inverseRead caller noQuantum m ell width)
        (Inputs.input (Stream.input caller noQuantum m ell width modulus)) index path.1
      have head := paid.trans_eq (show _ = Stream.stageCountBound width ell position from by
        simp only [Stream.stageCountBound, Fin.val_rev, index])
      have tail := earlier (position + 1) (by omega) path.2
      change List.length (_ ++ _) ≤ _
      rw [List.length_append]
      exact Nat.add_le_add head tail

/-- Every syntactic path of the actual paid member fits its independent closed event count. -/
lemma program_eventCount_le (generator target : CInputRef caller (.unsignedWord width))
    (path : (program caller noQuantum m ell width generator target modulus).Path) :
    ((program caller noQuantum m ell width generator target modulus).eventTrace path).length ≤
      programEventCountBound m ell width := by
  have first := Stream.suffix_count caller noQuantum m ell width generator modulus
    (ell + m) 0 (by omega) path.1
  have inverse := Inputs.body_count (Stream.input caller noQuantum m ell width target)
    (Stream.input caller noQuantum m ell width modulus) path.2.1
  have last := second_suffix_count caller noQuantum m ell width modulus ell 0 (by omega) path.2.2
  change List.length (_ ++ (_ ++ _)) ≤ _
  rw [List.length_append, List.length_append]
  exact Nat.add_le_add first (Nat.add_le_add inverse last)

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
