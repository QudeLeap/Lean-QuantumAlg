/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Util.FiniteCyclicDLP
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Batch.Size
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Literal.Time
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Size
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Scalar
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Size
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Recovery.Native.Size
import all QuantumAlg.Primitives.QFT.Native.Size
import all QuantumAlg.Primitives.QFT.Source.Size

/-! # Width-only static syntax of the original native all-order solver -/

namespace QuantumAlg.FiniteCyclicDLP.OrderEndpoint

open scoped BigOperators

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]

omit [Fintype G] in
private lemma intrinsicAllowance_le (P : KnownOrderProblem G)
    (expansion : OrderExpansion P.order) :
    OrderPreparation.Native.intrinsicCodeAllowance expansion ≤
      8 + 41 * OrderPreparation.width P := by
  have fit := OrderPreparation.Native.intrinsicWidth_le P expansion
  have span := OrderPreparation.orderPreparation_gaps_le_span expansion
  have start := OrderPreparation.first_le_last expansion
  unfold OrderPreparation.Intrinsic.width at fit
  rw [OrderPreparation.Native.intrinsicCodeAllowance, Finset.sum_add_distrib,
    ← Finset.mul_sum, OrderPreparation.orderPreparation_gapWidths_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Count the stored allocation, sample, measurement and recovery syntax. -/
macro "orderedDLPSizeBound% " width:term:max repeats:term:max : term =>
  `(let inverse := $width * $width + 4 * $width + 2 * ($width / 2) + 4
    let word := 25 + 82 * $width + 44 * inverse
    1 + (9 + 4 * ($repeats * (2 * $width)) + $repeats * (word + 1)) +
      (2 + (7 + $repeats * (26 * $width + 251))))

/-- Every stored bank and every stored arm of the same native run is included. -/
macro "orderedDLPCodeSize% " order:term:max : term =>
  `(let width := Nat.clog 2 (12 * $order)
    let repeats := orderedDLPRepeat% $order
    orderedDLPSizeBound% width repeats)

omit [Fintype G] in
/-- The last binary gap is physically bounded by the original fitted exponent register. -/
lemma orderedCodeSize_le_literal (P : KnownOrderProblem G) :
    orderedCodeSize P ≤ orderedDLPCodeSize% (P.order) := by
  let w := OrderPreparation.width P
  let c := sampleCount P
  let expansion := OrderExecution.canonicalExpansion P
  let qft := w * w + 4 * w + 2 * (w / 2) + 4
  have each : OrderBatch.wordCodeSize P expansion ≤ 25 + 82 * w + 44 * qft := by
    have prepare := intrinsicAllowance_le P expansion
    simp only [OrderBatch.wordCodeSize, QuantumFourierTransform.Native.inverseCodeSize,
      QuantumFourierTransform.Source.codeSize]
    change 9 + 2 * OrderPreparation.Native.intrinsicCodeAllowance expansion + 2 * (22 * qft) ≤ _
    omega
  have family := Nat.mul_le_mul_left c (Nat.add_le_add_right each 1)
  have readouts : OrderExecution.sampleWidth P = 2 * w := by
    change w + w = 2 * w
    omega
  calc
    orderedCodeSize P ≤ orderedDLPSizeBound% w c := by
      rw [orderedCodeSize, orderedSamplingCodeSize, OrderBatch.samplingCodeSize,
        retainedRecoveryCodeSize, OrderRecovery.Native.recoveryCodeSize, readouts]
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left family _) _) _
    _ ≤ orderedDLPCodeSize% (P.order) :=
      (congrArg (fun repeats => orderedDLPSizeBound% w repeats) (orderedDLPRepeat_eq P).symm).le

/-- The fixed all-order program meets its literal width-only syntax ceiling. -/
lemma ordered_code_size_le_literal (P : KnownOrderProblem G) :
    (code P).size ≤ orderedDLPCodeSize% (P.order) :=
  (ordered_code_size_le P).trans (orderedCodeSize_le_literal P)

end

end QuantumAlg.FiniteCyclicDLP.OrderEndpoint
