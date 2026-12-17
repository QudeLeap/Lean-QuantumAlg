/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Space
import Mathlib.Tactic.NormNum.NatLog
import all
  QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Instances.Native.RSA2048.Parameters

/-! # Retained physical frame of the fixed RSA-2048 run -/

namespace QuantumAlg.Factoring.RSA2048.Measured.Runtime

open Execution EkeraHastadStyle.Canonical

noncomputable section

attribute [local instance] RSA.Configuration.rsa2048

private lemma liveSpace_classicalBits (N : Nat) :
    RSA.Measured.Runtime.runtimeLiveSpace N 4 .classicalBits =
      RSA.Recycling.ClassicalFrame.classicalBits N 4 + (4 * arithmeticBits N + 1) + 0 +
        ((ShortDLP.CompiledMAU.Recycling.resultBits (shortLogBits N) (tradeoffBits N) +
          (arithmeticBits N - 2)) * CShape.bitWidth (.finite 2)) := by
  let classical := fun pool : SpacePool .quantum => pool .classicalBits
  have frame : RSA.Recycling.ClassicalFrame.frameSpace N 4 .classicalBits =
      RSA.Recycling.ClassicalFrame.classicalBits N 4 :=
    congrArg classical (RSA.Recycling.ClassicalFrame.rsaRecyclingFrame_frameSpace_eq N 4)
  change RSA.Recycling.ClassicalFrame.frameSpace N 4 .classicalBits +
    (4 * arithmeticBits N + 1) + 0 +
    ((ShortDLP.CompiledMAU.Recycling.resultBits (shortLogBits N) (tradeoffBits N) +
      (arithmeticBits N - 2)) * CShape.bitWidth (.finite 2)) = _
  exact congrArg (fun amount => amount + (4 * arithmeticBits N + 1) + 0 +
    ((ShortDLP.CompiledMAU.Recycling.resultBits (shortLogBits N) (tradeoffBits N) +
      (arithmeticBits N - 2)) * CShape.bitWidth (.finite 2))) frame

lemma liveSpace_fixed_bits {N : Nat} (model : NativeRSA2048.FixedWidthModel N) :
    RSA.Measured.Runtime.runtimeLiveSpace N 4 .classicalBits = 334_075 := by
  have members : RSA.membersPerBatch = 20 := rfl
  rw [liveSpace_classicalBits N, RSA.Recycling.ClassicalFrame.classicalBits,
    NativeRSA2048.model_modulusBits_eq model, NativeRSA2048.model_measurementBits_eq model,
    NativeRSA2048.model_arithmeticBits_eq model, NativeRSA2048.model_shortLogBits_eq model,
    NativeRSA2048.model_tradeoffBits_eq model, members]
  norm_num [NativeRSA2048.modulusBits,
    NativeRSA2048.primeBits, ShortDLP.CompiledMAU.Recycling.resultBits, CShape.bitWidth]

end

end QuantumAlg.Factoring.RSA2048.Measured.Runtime
