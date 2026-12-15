/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample.Budget
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Primitives.QFT.Native.Inverse.Depth
import all QuantumAlg.Core.Execution.Time

/-! # The original quantum-time bound of one fixed short-DLP member -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution

noncomputable section

/-- Native inverse Fourier depth includes the actual phase expansions and parallel reversal. -/
public def nativeFourierQuantumTimeBound (width : Nat) : Nat :=
  width + 5 * width.choose 2 + (if width / 2 = 0 then 0 else 3)

/-- One Hadamard layer and one declared query precede two parallel native inverse QFTs. -/
public def memberQuantumTimeBound (N : Nat) : Nat :=
  2 + max
    (nativeFourierQuantumTimeBound (tradeoffBits N + shortLogBits N))
    (nativeFourierQuantumTimeBound (tradeoffBits N))

/-- The actual member clock retains the two parallel Fourier dependency paths. -/
lemma declaredSample_memberDuration_quantum_le (N : Nat) :
    memberDuration N Resource.Event.quantumDuration ≤ memberQuantumTimeBound N := by
  have prepared := (DepthExpr.depthEval_mono Resource.Event.quantumDuration_le_one
    ((ShortDLP.DeclaredStage.prepare N (Native.parameters N)).eventDepth
      BitWord.model .empty)).trans_eq
    (UnitaryCircuit.unitaryCircuit_unit_depth_classical_context
      (ShortDLP.DeclaredStage.prepare N (Native.parameters N)) BitWord.model .empty)
  rw [ShortDLP.DeclaredStage.prepare_unitDepth] at prepared
  have preparedOne : DepthExpr.depthEval Resource.Event.quantumDuration
      ((ShortDLP.DeclaredStage.prepare N (Native.parameters N)).eventDepth
        BitWord.model .empty) ≤ 1 :=
    prepared.trans (by split <;> omega)
  have readout := (DepthExpr.depthEval_mono Resource.Event.quantumDuration_le_one
    ((ShortDLP.DeclaredStage.readout N (Native.parameters N)).eventDepth
      BitWord.model .empty)).trans_eq
    (UnitaryCircuit.unitaryCircuit_unit_depth_classical_context
      (ShortDLP.DeclaredStage.readout N (Native.parameters N)) BitWord.model .empty)
  rw [ShortDLP.DeclaredStage.readout_unitDepth,
    QuantumFourierTransform.Native.qftNative_inverseCircuit_unit_depth,
    QuantumFourierTransform.Native.qftNative_inverseCircuit_unit_depth] at readout
  change _ ≤ max
    (nativeFourierQuantumTimeBound (tradeoffBits N + shortLogBits N))
    (nativeFourierQuantumTimeBound (tradeoffBits N)) at readout
  simp only [memberDuration, DepthExpr.depthEval, Resource.Event.quantumDuration,
    Nat.mul_zero, Nat.add_zero]
  unfold memberQuantumTimeBound
  omega

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
