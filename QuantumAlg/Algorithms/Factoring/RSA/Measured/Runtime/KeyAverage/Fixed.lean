/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.KeyAverage.Generic
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.KeyAverage
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.KeyAverage.Inputs
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.FixedFour

/-! # Actual twenty-member RSA-2048 key average with arbitrary correlated caller inputs -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime.FixedKey

open Execution EkeraHastadStyle.Canonical

noncomputable section

attribute [local instance] Configuration.rsa2048

private abbrev Pair := QuantumAlg.RSA.RSAKeyPairBits 1024

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (environment : Model.Environment) {Reference : Register}
  (inputs : Pair → OracleInput .empty base Reference)

/-- Attach each original key's factor-free modulus input before its same actual run. -/
def keygenOutput (populated : Nonempty Pair) : PMF (Nat × Nat × Option Nat) :=
  GenericKey.keygenOutputDistribution base noQuantum environment inputs populated 4

private lemma borrowed_four_success {N : Nat} {External : Register}
    (initial : OracleInput .empty (borrowedContext base N) External)
    (key : NativeRSA2048.FixedKeyModel N)
    (legal : ∀ entry, 0 < (initial.state.block entry).mass →
      (entry.1.read (borrowedModulus base N)).toNat = N) :
    1 - NativeRSA2048.Calibration.twentyBatchFailure ^ 4 ≤
      ((borrowedRun base noQuantum N 4).outputDistribution environment initial).toOuterMeasure
        {value | value ≠ CShape.Value.optionNone} := by
  rw [borrowedRun_matches base noQuantum N key.1.input 4]
  have source := fixedFour_success (borrowedContext base N)
    (borrowedContext_empty base noQuantum N) N (borrowedModulus base N) environment
    initial legal key
  exact source

private lemma fixed_raw_probability (pair : Pair) (key : NativeRSA2048.FixedKeyModel pair.modulus) :
    1 - NativeRSA2048.Calibration.twentyBatchFailure ^ 4 ≤
      (GenericKey.rawKeyBranch base noQuantum environment inputs 4 pair).toOuterMeasure
        {value | value ≠ CShape.Value.optionNone} := by
  let N := pair.modulus
  let initial : OracleInput .empty (borrowedContext base N) Reference :=
    inputWithModulus base N (inputs pair)
  have legal : ∀ entry, 0 < (initial.state.block entry).mass →
      (entry.1.read (borrowedModulus base N)).toNat = N :=
    inputWithModulus_admitted base N (inputs pair)
  have same : GenericKey.rawKeyBranch base noQuantum environment inputs 4 pair =
      (borrowedRun base noQuantum N 4).outputDistribution environment initial := rfl
  rw [same]
  exact borrowed_four_success base noQuantum environment (N := N) (External := Reference)
    initial key legal

private lemma fixed_key_success (pair : Pair) (good : ¬ GenericKey.exceptional pair) :
    1 - NativeRSA2048.Calibration.twentyBatchFailure ^ 4 ≤
      (GenericKey.keyBranch base noQuantum environment inputs 4 pair).toOuterMeasure
        Program.KeyAverage.successEvent := by
  let actual := GenericKey.rawKeyBranch base noQuantum environment inputs 4 pair
  have event := decoded_success_of_supported_factors pair.modulus pair.p pair.q actual
    (GenericKey.rawKeyBranch_some_sound base noQuantum environment inputs 4 pair)
  rw [GenericKey.keyBranch, event]
  exact fixed_raw_probability base noQuantum environment inputs pair (fixedKeyOfPair pair good)

private lemma support_floor (populated : Nonempty Pair) :
    1 - (ENNReal.ofReal (QuantumAlg.RSA.GeneratorOrder.keyFailureBound 1024) +
      NativeRSA2048.Calibration.twentyBatchFailure ^ 4) ≤
      (keygenOutput base noQuantum environment inputs populated).toOuterMeasure
        Program.KeyAverage.successEvent :=
  GenericKey.keygen_success_ge_loss base noQuantum environment inputs populated effective_width
    4 _ (fixed_key_success base noQuantum environment inputs)

/-- The original twenty-by-four key distribution succeeds with probability at least 0.99. -/
lemma success_ge_99 (populated : Nonempty Pair) :
    ENNReal.ofReal ((99 : Real) / 100) ≤
      (keygenOutput base noQuantum environment inputs populated).toOuterMeasure
        Program.KeyAverage.successEvent :=
  NativeRSA2048.Calibration.combinedSuccess_twentyByFour_ge_99.trans
    (support_floor base noQuantum environment inputs populated)

/-- Actual failure is strictly below 0.01 on the same original ordered-key distribution. -/
lemma failure_lt_onePercent (populated : Nonempty Pair) :
    1 - (keygenOutput base noQuantum environment inputs populated).toOuterMeasure
        Program.KeyAverage.successEvent < ENNReal.ofReal ((1 : Real) / 100) := by
  have actual := support_floor base noQuantum environment inputs populated
  have bounded :
      1 - (keygenOutput base noQuantum environment inputs populated).toOuterMeasure
          Program.KeyAverage.successEvent ≤
        ENNReal.ofReal (QuantumAlg.RSA.GeneratorOrder.keyFailureBound 1024) +
          NativeRSA2048.Calibration.twentyBatchFailure ^ 4 :=
    tsub_le_iff_right.mpr (tsub_le_iff_left.mp actual)
  exact bounded.trans_lt NativeRSA2048.Calibration.keygenFailure_twentyByFour_lt_onePercent

end

end QuantumAlg.Factoring.RSA.Measured.Runtime.FixedKey
