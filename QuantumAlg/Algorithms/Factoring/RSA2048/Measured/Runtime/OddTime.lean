/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.OddTime
import all
  QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Instances.Native.RSA2048.Parameters

/-! # Original quantum duration ceiling for the supported native four-batch execution -/

namespace QuantumAlg.Factoring.RSA2048.Measured.Runtime

open Execution EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime

noncomputable section

attribute [local instance] RSA.Configuration.rsa2048

/-- The independent physical clock formula leaves the original published upper bound intact. -/
lemma runtime_oddTime_bound {N : Nat} (model : NativeRSA2048.FixedWidthModel N) :
    RSA.Measured.Runtime.runOddQuantumTimeBound N 4 ≤ 110_026_640_794_801 := by
  have members : RSA.membersPerBatch = 20 := rfl
  unfold RSA.Measured.Runtime.runOddQuantumTimeBound RSA.Measured.Runtime.membersOddQuantumTimeBound
  rw [NativeRSA2048.model_shortLogBits_eq model, NativeRSA2048.model_tradeoffBits_eq model,
    NativeRSA2048.model_arithmeticBits_eq model, members]
  norm_num [NativeRSA2048.primeBits,
    NativeRSA2048.modulusBits, Member.Trial.roundOddQuantumTimeBound,
    Member.programOddQuantumTimeBound, Stream.suffixOddTime, Nat.choose_two_right,
    ShortDLP.CompiledMAU.Recycling.Measured.Resources.feedbackWork,
    MAU.Multiplication.Gidney.Measured.Runtime.MAC.oddRowTime]

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) {N : Nat}

/-- Every supported path of the same four-batch stored-modulus run meets the old clock. -/
lemma runtime_supported_oddTime_le (model : NativeRSA2048.FixedWidthModel N)
    (specification : Input N) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (environment : RSA.Measured.Runtime.Model.Environment) {Reference : Register}
    (state : ExecutionState (Store base × RSA.Measured.Runtime.Model.HiddenState)
      (base.register.prod Reference))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (path : (RSA.Measured.Runtime.run base noQuantum N modulus specification 4).code.Path)
    (supported : (RSA.Measured.Runtime.run base noQuantum N modulus specification 4).Supports
      environment Reference state path) :
    (RSA.Measured.Runtime.run base noQuantum N modulus specification 4).code.quantumTime path ≤
      110_026_640_794_801 := by
  have large : 5 ≤ arithmeticBits N := by
    rw [NativeRSA2048.model_arithmeticBits_eq model]
    decide
  have odd : Odd N := by
    rw [model.modulus_eq]
    exact RSA.Measured.measuredRSA_orderedKey_odd model.pair
  exact (RSA.Measured.Runtime.positive_supported_odd_time base noQuantum N modulus specification
    environment large odd 3 state admitted path supported).trans (runtime_oddTime_bound model)

end

end QuantumAlg.Factoring.RSA2048.Measured.Runtime
