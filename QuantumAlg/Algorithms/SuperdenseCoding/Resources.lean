/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.SuperdenseCoding.Construction
public import QuantumAlg.Algorithms.SuperdenseCoding.ContextResources
import all QuantumAlg.Algorithms.SuperdenseCoding.Construction
import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Resources.Execution
import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Resources.Ledger
import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Resources.Space
import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Size

/-! # Native events, peak space, quantum time and static size of the actual program -/

namespace QuantumAlg.SuperdenseCoding.Execution

noncomputable section

open QuantumAlg.Execution

/-- Original native and measurement events plus actual classical encoding operations. -/
public def eventBudget (count : Nat) : ResourcePool model := nativeEventBudget count

/-- Supplied systems, input and the reused result cells. -/
public def residentBudget (count : Nat) : SpacePool .quantum :=
  residentPeakBudget count

/-- The original retained result cells. -/
public def auxiliaryBudget (count : Nat) : SpacePool .quantum :=
  auxiliaryPeakBudget count

/-- A nonempty parallel bank takes at most four quantum layers. -/
@[expose] public def timeBudget (count : Nat) : Nat := if count = 0 then 0 else 4

/-- Literal size of the fixed program, including both children of every stored selection. -/
@[expose] public def codeSizeBudget (count : Nat) : Nat := 24 * count + 17

/-- Every path charges the full classical and quantum ledger. -/
public lemma superdense_code_events (count : Nat) (path : (code count).Path) :
    (code count).resourcePool path ≤ eventBudget count :=
  nativeCode_pool count path

/-- The actual two-layer encoder and parallel decoder preserve the source time bound. -/
public lemma superdense_code_time (count : Nat) (path : (code count).Path) :
    (code count).quantumTime path ≤ timeBudget count := by
  cases count with
  | zero => exact (empty_native_quantumTime path).le
  | succ count => exact nativeCode_quantumTime_le _ path

/-- The exact live roles of the fixed program fit the public limits. -/
public lemma superdense_code_space (count : Nat) (path : (code count).Path) :
    (code count).peakResidentSpace path ≤ residentBudget count ∧
      (code count).peakAuxiliarySpace path ≤ auxiliaryBudget count :=
  nativeCode_space count path

/-- Count every stored branch and actual measurement without an input or witness. -/
public lemma superdense_code_size (count : Nat) :
    (code count).size = codeSizeBudget count :=
  nativeCode_size count

end
end QuantumAlg.SuperdenseCoding.Execution
