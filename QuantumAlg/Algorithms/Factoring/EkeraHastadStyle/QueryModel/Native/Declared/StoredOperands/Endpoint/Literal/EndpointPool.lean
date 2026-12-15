/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Recovery
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.DrawPool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.MemberPool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.OperationPools
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Scan.Tail
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Complete.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Sampling.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Resources.Cells
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample.Budget

/-! # The exact public event expression of the actual EH entry -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

private def literalMember (N first ell : Nat) : ResourcePool (model N) :=
  let execution := model N
  let measured := first + ell
  let choices := first.choose 2 + ell.choose 2
  ResourcePool.scale measured
    (ResourcePool.singleton (model := execution) (.gate .singleQubit)) +
  (ResourcePool.singleton (model := execution) (.oracle .groupOperation) +
    (ResourcePool.singleton (model := execution) (.gate .singleQubit) (measured + 3 * choices) +
      ResourcePool.singleton (model := execution) (.gate .cnot)
        (2 * choices + 3 * (first / 2 + ell / 2)))) +
  (measured • ResourcePool.singleton (model := execution) (.measurement (2 : ℕ+)) +
    ResourcePool.singleton (model := execution)
      (.classicalOperation (.nominalEncoding (.packFiniteBits measured))))

private def literalMemberSetup (N q width : Nat) : ResourcePool (model N) :=
  ResourcePool.ofList (model := model N)
    [.classicalOperation (.wordResize q width),
      .classicalOperation (.residueEncoding .pack width),
      .classicalOperation (.wordUnary .decrement (width + 1)),
      .classicalOperation (.wordUnary .shiftRight (width + 1))] +
    (show ResourcePool (model N) from
      literalPower (model N).quantumOracles width (width + 1))

private def literalMemberCopy (N measured : Nat) : ResourcePool (model N) :=
  ResourcePool.singleton (model := model N)
    (.classicalOperation (.nominalEncoding (.packFiniteBits measured)))

private def literalReset (N width : Nat) : ResourcePool (model N) :=
  ResourcePool.scale width
    (ResourcePool.singleton (model := model N) (.measurement (2 : ℕ+)) +
      ResourcePool.singleton (model := model N) (.gate .singleQubit))

private def literalSelectAndPack (N q : Nat) : ResourcePool (model N) :=
  ResourcePool.ofList (model := model N)
    [.classicalOperation (.nominalEncoding (.unpackOption q)),
      .classicalOperation (.wordUnary .copy q), .classicalOperation (.bit .copy)] +
    ResourcePool.singleton (model := model N)
      (.classicalOperation (.nominalEncoding (.packOption q)))

private def literalDraw (N q width : Nat) : ResourcePool (model N) :=
  let execution := model N
  ResourcePool.singleton (model := execution) (.classicalOperation (.randomBits (16 * q))) +
  (ResourcePool.singleton (model := execution)
    (.classicalOperation (.wordResize (width + 1) (q + 1))) +
    (ResourcePool.scale 16 (literalProposal N q (q + 1)) + literalDecision N q (q + 1)))

private def literalRoundEnvelope (N q m ell width wide : Nat) (initial : Bool) :
    ResourcePool (model N) :=
  let execution := model N
  let first := ell + m
  let measured := first + ell
  let qubits := measured + q
  let reset := literalReset N qubits
  let draw := literalDraw N q width
  let prep := ResourcePool.scale qubits
    (ResourcePool.singleton (model := execution) (.preparation (2 : ℕ+)))
  let member := literalMember N first ell + literalMemberSetup N q width
  let copy := literalMemberCopy N measured
  let reuse := (reset + member) + copy
  let sampling := if initial then (draw + prep) + ((member + copy) + ResourcePool.scale 15 reuse)
    else draw + ResourcePool.scale 16 reuse
  let recovery := literalRecoveryPool N q m ell wide (width + 1)
  (sampling + recovery) + (literalSelectAndPack N q + reset)

/-- Independent completed native allowance before printing its fields in the public owner. -/
def literalEndpointEvents (N count : Nat) : ResourcePool (model N) :=
  let q := Nat.clog 2 N
  let width := Nat.clog 2 (N + 1)
  let m := q / 2 + 1
  let ell := (m + 1) / 2
  let wide := 2 * (2 ^ 20 * (Nat.size N + ell + m + 1)) + 2
  if count = 0 then 0 else literalRoundEnvelope N q m ell width wide true +
    ResourcePool.scale (count - 1) (literalRoundEnvelope N q m ell width wide false)

private lemma initial_eq_literal (N : Nat) :
    let q := Nat.clog 2 N
    let width := Nat.clog 2 (N + 1)
    let m := q / 2 + 1
    let ell := (m + 1) / 2
    let wide := 2 * (2 ^ 20 * (Nat.size N + ell + m + 1)) + 2
    firstCompletedPool N = literalRoundEnvelope N q m ell width wide true := by
  dsimp only
  unfold firstCompletedPool initialBatchEventBudget initialSamplingEventBudget roundTailPool
    drawPool copiedObservationPool copiedReusePool recoveryEventBudget
  rw [drawEventBudget_eq_literal, memberEventBudget_eq_literal, setupEventBudget_eq_literal,
    resetEventBudget_eq_literal, runtimeEventEnvelope_eq_literal, selectionEventBudget_eq_literal]
  unfold literalRoundEnvelope literalDraw literalMember literalMemberSetup literalMemberCopy
    literalSelectAndPack literalReset literalPower
  rfl

private lemma reuse_eq_literal (N : Nat) :
    let q := Nat.clog 2 N
    let width := Nat.clog 2 (N + 1)
    let m := q / 2 + 1
    let ell := (m + 1) / 2
    let wide := 2 * (2 ^ 20 * (Nat.size N + ell + m + 1)) + 2
    nextCompletedPool N = literalRoundEnvelope N q m ell width wide false := by
  dsimp only
  unfold nextCompletedPool reusedBatchEventBudget laterSamplingEventBudget roundTailPool
    drawPool copiedReusePool recoveryEventBudget
  rw [drawEventBudget_eq_literal, memberEventBudget_eq_literal, setupEventBudget_eq_literal,
    resetEventBudget_eq_literal, runtimeEventEnvelope_eq_literal, selectionEventBudget_eq_literal]
  unfold literalRoundEnvelope literalDraw literalMember literalMemberSetup literalMemberCopy
    literalSelectAndPack literalReset literalPower
  rfl

/-- The literal budget exposes native operations while keeping the original retry ledger. -/
lemma completedEventBudget_eq_literal (N count : Nat) :
    completedEventBudget N count = literalEndpointEvents N count := by
  cases count with
  | zero => rfl
  | succ count => simp only [completedEventBudget, literalEndpointEvents,
      Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, initial_eq_literal, reuse_eq_literal]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
