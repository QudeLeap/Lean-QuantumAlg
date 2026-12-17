/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Ledger
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Member
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.GateBudget
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Recovery.Shared

/-! # Literal independent whole-run native event coordinates -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution EkeraHastadStyle.Canonical
open EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

noncomputable section

/-- Native events of the actual stored classical data flow and original recovery pair sequence. -/
def literalRunClassical (N additionalMembers count : Nat) : ResourcePool Model :=
  let q := Nat.clog 2 N
  let w := Nat.clog 2 (N + 1)
  let m := q / 2 + 1
  let ell := (m + 1) / 2
  let wide := 2 * (2 ^ 20 * (Nat.size N + ell + m + 1)) + 2
  let members : ResourcePool Model :=
    ResourcePool.scale (additionalMembers + 2) (literalMemberClassical m ell w)
  let recovery : ResourcePool Model :=
    literalRecoveryPoolFor .empty q m ell wide (w + 1) additionalMembers
  let add : ResourcePool Model → ResourcePool Model → ResourcePool Model := (· + ·)
  let batch := add (literalDrawEnvelope q w) (add (literalSetupEnvelope q w) (add members recovery))
  if count = 0 then 0
  else add (literalPreparationClassical w)
    (add (ResourcePool.scale count batch) (literalSelectionClassical q count))

variable {batchExtra : Nat} [configuration : Configuration batchExtra]

private lemma activeClassical_eq_literal (N : Nat) (positive : 0 < arithmeticBits N) :
    let q : Nat := Nat.clog 2 N
    let w : Nat := Nat.clog 2 (N + 1)
    let m : Nat := q / 2 + 1
    let ell : Nat := (m + 1) / 2
    let wide : Nat := 2 * (2 ^ 20 * (Nat.size N + ell + m + 1)) + 2
    activeBatchClassicalBudget N =
      ResourcePool.scale (Configuration.additionalMembers + 2) (literalMemberClassical m ell w) +
        literalRecoveryPoolFor .empty q m ell wide (w + 1) Configuration.additionalMembers := by
  dsimp only
  unfold activeBatchClassicalBudget batchMembersClassicalBudget batchRecoveryClassicalBudget
  rw [memberClassical_eq_literal _ _ _ positive, runtimeEventEnvelope_eq_literalFor]
  rfl

lemma runClassicalBudget_eq_literal (N count : Nat) (positive : 0 < arithmeticBits N) :
    runClassicalBudget N count = literalRunClassical N Configuration.additionalMembers count := by
  cases count with
  | zero => rfl
  | succ count =>
      simp only [runClassicalBudget, literalRunClassical, Nat.succ_ne_zero, ite_false,
        completeBatchClassicalBudget, preparationClassicalBudget_eq_literal,
        drawEnvelope_eq_literal, setupEnvelope_eq_literal, selectionClassicalBudget_eq_literal,
        activeClassical_eq_literal N positive]
      rfl

/-- All coordinates, including the five quantum coordinates and the classical operations. -/
def literalRunEvents (N additionalMembers count : Nat) : ResourcePool Model :=
  let q := Nat.clog 2 N
  let w := Nat.clog 2 (N + 1)
  let m := q / 2 + 1
  let ell := (m + 1) / 2
  if count = 0 then 0 else
    literalRunClassical N additionalMembers count +
      RSA2048.Measured.Runtime.literalPositiveQuantumBudget w m ell (additionalMembers + 2) count

lemma runEventBudget_eq_literal (N count : Nat) (positive : 0 < arithmeticBits N) :
    runEventBudget N count = literalRunEvents N Configuration.additionalMembers count := by
  cases count with
  | zero => rfl
  | succ count =>
      simp only [runEventBudget, literalRunEvents, Nat.succ_ne_zero, ite_false,
        runClassicalBudget_eq_literal N _ positive,
        RSA2048.Measured.Runtime.positiveQuantumBudget_eq_literal]
      rfl

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
