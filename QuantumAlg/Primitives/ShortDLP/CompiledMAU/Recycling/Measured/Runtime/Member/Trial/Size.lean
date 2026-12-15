/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.StageResources
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Resources
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.BankReset
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Size

/-! # Static bound for the actual paid member and same-bank restart -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial

noncomputable section

open Execution ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured.Runtime

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)
  (generator target : CInputRef caller (.unsignedWord width))
  (modulus : CInputRef caller (.unsignedWord (width + 1)))
  (result : CWriteRef caller (.bits (resultBits m ell)))

/-- Two actual streams, terminal packing, full parallel reset and actual reseeding. -/
def roundSizeLimit (m ell width : Nat) : Nat :=
  9 * (2 * width + 4) + 146 + Stream.suffixSizeBound width (ell + m) 0 +
    Stream.suffixSizeBound width ell 0

private lemma bankReset_size :
    (BankReset.code caller noQuantum m ell width).size = 9 * (2 * width + 4) + 5 := by
  have formula := ZReset.BankParallel.code_size (oracles := .empty)
    (BankReset.measuredBankReset_allQubits caller noQuantum m ell width) BitWord.model .empty
  exact formula.trans (by rw [systemCount_eq, ite_eq_right (by omega)])

private lemma runtimeSeed_size_le :
    (Preparation.seedProgram width (context_wires caller noQuantum m ell width)
      (Stream.input caller noQuantum m ell width modulus)).size ≤ 12 := by
  cases width with
  | zero => exact (Preparation.seedProgram_zero_size _ _).le.trans (by decide)
  | succ width => exact (Preparation.seedProgram_size width _ _).le

private lemma restart_size_le :
    (restart caller noQuantum m ell width modulus).size ≤ 9 * (2 * width + 4) + 18 := by
  have reset := bankReset_size caller noQuantum m ell width
  have seed := runtimeSeed_size_le caller noQuantum m ell width modulus
  change 1 + (BankReset.code caller noQuantum m ell width).size + _ ≤ _
  rw [reset]
  omega

private lemma sampled_size_le :
    (sampled caller noQuantum m ell width generator target modulus result).size ≤
      126 + Stream.suffixSizeBound width (ell + m) 0 + Stream.suffixSizeBound width ell 0 := by
  have member := Member.member_size caller noQuantum m ell width modulus generator target
  have packed : (pack caller noQuantum m ell width result).size = 1 := rfl
  change 1 + (Member.program caller noQuantum m ell width generator target modulus).size +
    (pack caller noQuantum m ell width result).size ≤ _
  omega

/-- The bound counts the actual native syntax, including both reset and arithmetic branches. -/
lemma round_size_le :
    (round caller noQuantum m ell width generator target modulus result).size ≤
      roundSizeLimit m ell width := by
  have samples := sampled_size_le caller noQuantum m ell width generator target modulus result
  have reset := restart_size_le caller noQuantum m ell width modulus
  change 1 + (sampled caller noQuantum m ell width generator target modulus result).size +
    (restart caller noQuantum m ell width modulus).size ≤ _
  unfold roundSizeLimit
  omega

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial
