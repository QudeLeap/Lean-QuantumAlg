/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Size.Complete
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Arithmetic

/-! # Literal syntax budget for the original complete stored RSA run -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime

private def stageSyntax (width : Nat) : Nat :=
  let row : Nat := 516 * width + 92 * (width - 1) + 2 * (width - 2) + 159
  19 + (if width = 0 then 1 else 2 * (width * (row + 1) + 1) + 6 * width + 146)

private def suffixSyntax (width length : Nat) : Nat :=
  1 + (length * stageSyntax width + 6 * Nat.choose length 2)

private lemma suffixSizeBound_eq_arithmetic (width length : Nat) :
    Stream.suffixSizeBound width length 0 = suffixSyntax width length := by
  simp only [Stream.suffixSizeBound, Stream.sumBound_affine, suffixSyntax,
    ShortDLP.CompiledMAU.Recycling.Measured.Resources.feedbackWork,
    Nat.mul_zero, Nat.zero_add]
  unfold stageSyntax Stream.paidSize
    MAU.Multiplication.Gidney.Measured.Runtime.MAC.rowSizeBound
  rw [Nat.add_comm 19]

private def memberSyntax (m ell width : Nat) : Nat :=
  9 * (2 * width + 4) + 146 + suffixSyntax width (ell + m) + suffixSyntax width ell

private lemma memberSizeLimit_eq_arithmetic (N : Nat) :
    let q : Nat := Nat.clog 2 N
    let m : Nat := q / 2 + 1
    let ell : Nat := (m + 1) / 2
    memberSizeLimit N = memberSyntax m ell (Nat.clog 2 (N + 1)) := by
  simp only [memberSizeLimit, Member.Trial.roundSizeLimit, memberSyntax,
    suffixSizeBound_eq_arithmetic]
  rfl

private def literalBatchSize (q width m ell wide additionalMembers : Nat) : Nat :=
  let draw := Nat.add (Nat.mul 96 q) 390
  let setup := Nat.add (Nat.mul 18 (Nat.succ width)) 20
  let span := Nat.add (Nat.add ell m) ell
  let recovery := LatticeFixedBatchRecoveryMachine.recoverySizeArithmetic q span wide
    additionalMembers
  let samples := Nat.add 1 (Nat.mul (Nat.add additionalMembers 2)
    (Nat.succ (memberSyntax m ell width)))
  Nat.add (Nat.add (Nat.add draw setup) samples) recovery

private def literalPositiveSize (width measured additionalMembers count batch : Nat) : Nat :=
  let frame := Nat.add 13 (Nat.mul count (Nat.add (Nat.mul 2 (Nat.add additionalMembers 2)) 8))
  let prepare := Nat.add (Nat.mul 2 (Nat.add measured (Nat.sub width 2)))
    (if width = 0 then 5 else 16)
  let selection := Nat.add (Nat.mul 10 count) 6
  let repeated := Nat.mul (Nat.sub count 1) (Nat.add 4 batch)
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 8 frame) prepare) batch) selection) repeated

/-- The literal ledger counts every stored row, recovery pair, and branch. -/
def literalSyntaxBudget (N additionalMembers count : Nat) : Nat :=
  let q := Nat.clog 2 N
  let width := Nat.clog 2 (Nat.succ N)
  let m := Nat.succ (q / 2)
  let ell := Nat.succ m / 2
  let measured := Nat.add (Nat.add ell m) ell
  let wide := Nat.add (Nat.mul 2 (Nat.mul (2 ^ 20) (Nat.size N + ell + m + 1))) 2
  let batch := literalBatchSize q width m ell wide additionalMembers
  if count = 0 then 1 else literalPositiveSize width measured additionalMembers count batch

lemma codeSizeLimit_eq_literalSyntax
    {batchExtra : Nat} [configuration : Configuration batchExtra] (N count : Nat) :
    codeSizeLimit N count = literalSyntaxBudget N Configuration.additionalMembers count := by
  cases count with
  | zero => rfl
  | succ later =>
      simp only [codeSizeLimit, literalSyntaxBudget, ite_eq_right (Nat.succ_ne_zero later),
        positiveCodeSizeLimit, batchComponentsBound, memberGroupBound,
        literalBatchSize, literalPositiveSize,
        memberSizeLimit_eq_arithmetic,
        LatticeFixedBatchRecoveryMachine.runtimeRecoverySizeLimit_eq_arithmetic]
      rfl

end QuantumAlg.Factoring.RSA.Measured.Runtime
