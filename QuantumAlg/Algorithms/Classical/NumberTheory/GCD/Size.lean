/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Classical.NumberTheory.GCD.Endpoint
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Algorithms.Classical.NumberTheory.GCD.Endpoint
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Size

/-! # Static size of the native GCD endpoint -/

namespace QuantumAlg.ClassicalEndpoints.NumberTheory.GCD

/-- Both stored remainder arms are counted even when the width is zero. -/
public lemma algorithm_codeSize (width : Nat) : (algorithm width).run.code.size = 28 := by
  change (code width).size = 28
  unfold code
  exact ClassicalRoutines.NumberTheory.GCD.retainedCircuit_size
    (model := .classical BitWord.model .empty) (ctx := inputContext width)
    (width := width) (inputRef width) ⟨1⟩ (resultFresh width)

end QuantumAlg.ClassicalEndpoints.NumberTheory.GCD
