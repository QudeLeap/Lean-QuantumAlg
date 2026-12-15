/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.PackedSample
import all QuantumAlg.Util.Classical.OrderRecovery

/-! # Pure labels for the original and capacity Shor readouts -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime

/-- Purely identify the original finite source label in the actual stored convention. -/
def sampleRead {width : Nat} : (CShape.bits width).Value → Fin (2 ^ width)
  | .bits values => ClassicalAlgorithms.OrderRecovery.fullRegisterIndex values

/-- Read the actual phase bits without performing classical recovery. -/
def phaseRead {width : Nat} : (CShape.bits width).Value → (Fin width → Bool)
  | .bits values => values

lemma sampleRead_stored {width : Nat} (sample : Fin (2 ^ width)) :
    sampleRead (.bits (Sampler.PackedSample.storedBits sample)) = sample :=
  ClassicalAlgorithms.OrderRecovery.fullRegisterIndex_terminalMeasurement width sample

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime
