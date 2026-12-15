/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Classical.Recovery.OrderRecovery.Contract
import all QuantumAlg.Algorithms.Classical.Recovery.OrderRecovery.Contract

/-! # Public order recovery and the direct correctness projection -/

namespace QuantumAlg.ClassicalEndpoints.Recovery.OrderRecovery

/-- The named algorithm satisfies the original first-acceptance result and all bounds. -/
public lemma algorithm_solves {modulusWidth phaseBits : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec modulusWidth) :
    (algorithm (phaseBits := phaseBits) spec).Solves (problem (phaseBits := phaseBits) spec) :=
  complete_correct spec

end QuantumAlg.ClassicalEndpoints.Recovery.OrderRecovery
