/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Classical.Recovery.OrderRecovery
public import QuantumAlg.Components.Classical.OrderRecovery.Native.Size
import all QuantumAlg.Algorithms.Classical.Recovery.OrderRecovery
import all QuantumAlg.Algorithms.Classical.Endpoint
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Size

/-! # Static size of the complete separately registered classical recovery -/

namespace QuantumAlg.ClassicalEndpoints.Recovery.OrderRecovery

open ClassicalRoutines.OrderRecovery.Native

/-- Every stored cursor branch, exponent bit, and retained cell contributes to the endpoint. -/
public lemma algorithm_codeSize {modulusWidth phaseBits : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec modulusWidth) :
    (algorithm (phaseBits := phaseBits) spec).run.code.size =
      retainedCodeSize modulusWidth phaseBits := by
  have bounded := retainedCircuit_size (model := .classical BitWord.model .empty)
    (ctx := Standard.pre (inputShape modulusWidth phaseBits)) (modulusWidth := modulusWidth)
    (phaseBits := phaseBits) ⟨spec⟩ (inputRef modulusWidth phaseBits)
    Standard.resultKey (Standard.resultFresh (inputShape modulusWidth phaseBits))
  exact bounded

end QuantumAlg.ClassicalEndpoints.Recovery.OrderRecovery
