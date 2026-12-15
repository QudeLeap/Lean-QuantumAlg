/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.CorrectedSchedule.Size
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Native.ForwardBudgetSyntax
import all QuantumAlg.Primitives.MAU.Multiplication.Accumulate.Gidney.Stages

/-! # Literal stored-syntax allowance for shared EEA and the original Gidney accumulator -/

namespace QuantumAlg.MAU.Inversion.SharedEEA

/-- Expand the original corrected schedule's stored-syntax budget using only width. -/
macro "sharedEEACorrectedSize% " argument:term:max : term =>
  `(let width : Nat := $argument
    let initial := sharedEEAInitialBudget% width
    let microstep := sharedEEAMicrostepBudget% width
    let biFlip := sharedEEABiFlipBudget% (width + 3)
    2 * (initial + microstep + biFlip + 2) +
      (width.size + 2) * (6 * (width + 2) + 3) + 10)

/-- The original Gidney accumulator uses one fixed bound per selected stage. -/
macro "mauGidneyAccumulateStage% " argument:term:max : term =>
  `(let width : Nat := $argument
    let biFlip := sharedEEABiFlipBudget% width
    let comparison := sharedEEAComparisonBudget% width
    let modularOffset := 3 * (2 * biFlip + 2 * comparison)
    if width ≤ 2 then 9 else 4 * modularOffset)

lemma literal_correctedSize (width : Nat) :
    sharedEEACorrectedSize% width = CorrectedSchedule.codeSize width := rfl

lemma literal_gidneyAccumulateStage (width : Nat) :
    mauGidneyAccumulateStage% width = Multiplication.Accumulate.Gidney.stageEventBound width := rfl

end QuantumAlg.MAU.Inversion.SharedEEA
