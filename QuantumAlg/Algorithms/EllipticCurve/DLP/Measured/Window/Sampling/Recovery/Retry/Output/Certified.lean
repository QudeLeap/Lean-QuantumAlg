/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Recovery.Equation
import all QuantumAlg.Util.EllipticCurve.DLP
import all QuantumAlg.Util.FiniteCyclicDLP.SecretInput
import all QuantumAlg.Components.Classical.EllipticCurve.Input.Validity
import all QuantumAlg.Util.PMF.TwoOutput
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Values
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Pack
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Verifier

/-! # The certified stored candidate identifies the unique original scalar in the actual output -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution PrimeFieldShortWeierstrass ClassicalRoutines.EllipticCurve
open FiniteCyclicDLP FiniteCyclicDLP.Canonical.Probability
open Arithmetic.Point.Window.Sampling.Recovery

private lemma word_eq_truncated_of_toNat {words : Nat} (word : CShape.Word words)
    (value : Nat) (fits : value < 2 ^ words) (correct : word.toNat = value) :
    word = CShape.wordOfNat words value := by
  have valueOfWord : (CShape.wordOfNat words value).toNat = value :=
    (CShape.wordOfNat_val words value).trans (Nat.mod_eq_of_lt fits)
  exact WindowTables.TableFrame.unsignedWord_toNat_injective (correct.trans valueOfWord.symm)

private lemma certified_scalar_eq_secret {width scalarWidth : Nat}
    (witness : Input.Witness width scalarWidth)
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (candidate : Nat) (proved : Sampling.CertifiedScalar witness candidate) :
    candidate = secret.secret.val := by
  let curve := witness.curve.curve
  let problem : KnownOrderProblem curve.GroupPoint := ECDLP.Canonical.problem witness.instanceData
  let _ : Fact witness.curve.field.modulus.Prime := witness.curve.primeFact
  exact (ECDLP.Measured.bounded_groupScalar_eq_target_iff problem secret candidate proved.1).mp
    proved.2

private lemma capacity_secret_fits {width scalarWidth : Nat}
    (witness : Input.Witness width scalarWidth)
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData)) :
    secret.secret.val < 2 ^ (scalarWidth + 4) := by
  let problem := ECDLP.Canonical.problem witness.instanceData
  let _ : NeZero problem.order := ⟨problem.order_ne_zero⟩
  have below : secret.secret.val < problem.order := ZMod.val_lt secret.secret
  have cap : problem.order ≤ 2 ^ scalarWidth := witness.order_le_capacity
  exact (below.trans_le cap).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ 4))

private lemma certified_stored_word_eq_secret {width scalarWidth : Nat}
    (witness : Input.Witness width scalarWidth)
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (word : CShape.Word (scalarWidth + 4)) (proved : Sampling.CertifiedScalar witness word.toNat) :
    word = CShape.wordOfNat (scalarWidth + 4) secret.secret.val :=
  word_eq_truncated_of_toNat word secret.secret.val (capacity_secret_fits witness secret)
    (certified_scalar_eq_secret witness secret word.toNat proved)

private lemma verified_option_success_bound {shape : CShape}
    (observed : PMF (CShape.option shape).Value) (wanted : shape.Value)
    (certifies : ∀ word, observed (.optionSome word) ≠ 0 → word = wanted)
    (error : ℝ) (nonnegative : 0 ≤ error)
    (failure : observed .optionNone ≤ ENNReal.ofReal error) :
    ENNReal.ofReal (1 - error) ≤ observed (.optionSome wanted) := by
  have zero : ∀ value, value ≠ .optionNone → value ≠ .optionSome wanted →
      observed value = 0 := by
    intro value absent unequal
    cases value with
    | optionNone => exact False.elim (absent rfl)
    | optionSome word =>
      by_contra live
      exact unequal (congrArg CShape.Value.optionSome (certifies word live))
  have lower := QuantumAlg.PMF.success_ge_of_failure_le observed .optionNone
    (.optionSome wanted) (by
      intro same
      cases same) zero (ENNReal.ofReal error)
    failure
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 nonnegative] at lower
  exact lower

private lemma certified_retry_success_bound {width scalarWidth : Nat}
    (witness : Input.Witness width scalarWidth)
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (observed : PMF (CShape.option (.unsignedWord (scalarWidth + 4))).Value)
    (certified : ∀ value, observed value ≠ 0 → CertifiedRetryOutput witness value)
    (error : ℝ) (nonnegative : 0 ≤ error)
    (failure : observed .optionNone ≤ ENNReal.ofReal error) :
    ENNReal.ofReal (1 - error) ≤ observed
      (.optionSome (CShape.wordOfNat (scalarWidth + 4) secret.secret.val)) :=
  verified_option_success_bound observed (CShape.wordOfNat (scalarWidth + 4) secret.secret.val)
    (fun word live => certified_stored_word_eq_secret witness secret word
      (certified (.optionSome word) live)) error nonnegative failure

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
