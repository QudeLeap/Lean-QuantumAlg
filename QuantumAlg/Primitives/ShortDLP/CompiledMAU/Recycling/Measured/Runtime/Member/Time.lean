/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.StageResources

/-! # Independent quantum time of the actual two-stream member -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

open Execution ShortDLP.CompiledMAU.Recycling.Measured

noncomputable section

/-- Both real streams charge their original precisions and triangular feedback schedules. -/
def quantumTimeBound (m ell width : Nat) : Nat :=
  Stream.sumBound (Stream.stageTimeBound width) (ell + m) 0 +
    Stream.sumBound (Stream.stageTimeBound width) ell 0

/-- The paid inverse has zero quantum duration within the same actual reused bank. -/
lemma program_quantumTime_le (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell width : Nat)
    (generator target : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (path : (program caller noQuantum m ell width generator target modulus).Path) :
    (program caller noQuantum m ell width generator target modulus).quantumTime path ≤
      quantumTimeBound m ell width := by
  have first := Stream.suffix_quantumTime caller noQuantum m ell width generator modulus
    (ell + m) 0 (by omega) path.1
  have inverse := Inputs.body_quantumDepth (Stream.input caller noQuantum m ell width target)
    (Stream.input caller noQuantum m ell width modulus) path.2.1
  have second := second_suffix_quantumTime caller noQuantum m ell width modulus ell 0
    (by omega) path.2.2
  change (Stream.suffix caller noQuantum m ell width generator modulus
    (ell + m) 0 (by omega)).quantumTime path.1 +
    ((prepareInverse caller noQuantum m ell width target modulus).quantumTime path.2.1 +
      (secondStream caller noQuantum m ell width modulus).quantumTime path.2.2) ≤ _
  change (prepareInverse caller noQuantum m ell width target modulus).quantumTime path.2.1 = 0
    at inverse
  exact Nat.add_le_add first
    ((Nat.add_le_add inverse.le second).trans_eq (Nat.zero_add _))

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
