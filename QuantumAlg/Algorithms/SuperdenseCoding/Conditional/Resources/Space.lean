/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Program
import all QuantumAlg.Algorithms.SuperdenseCoding.ContextResources
import all QuantumAlg.Core.Execution.Circuit.Allocation

/-! # Original live roles of the result-cell based fixed program -/

namespace QuantumAlg.SuperdenseCoding.Execution

noncomputable section

open QuantumAlg.Execution

private abbrev residentPeakBudget (count : Nat) := baseResidentBudget count
private abbrev auxiliaryPeakBudget (count : Nat) := baseAuxiliaryBudget count

private lemma nativeCode_space (count : Nat) (path : (nativeCode count).Path) :
    (nativeCode count).peakResidentSpace path ≤ residentPeakBudget count ∧
      (nativeCode count).peakAuxiliarySpace path ≤ auxiliaryPeakBudget count :=
  ⟨(((nativeCode count).fixed_peakResidentSpace path).trans
      (superdense_context_resident count)).le,
    (((nativeCode count).fixed_peakAuxiliarySpace path).trans
      (superdense_context_auxiliary count)).le⟩

end

end QuantumAlg.SuperdenseCoding.Execution
