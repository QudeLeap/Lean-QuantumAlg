/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Size

/-!
# Independent syntax allowance for the complete borrowed-modulus EH code

The first batch allocates its actual selector and observation cells. Each
later batch reuses the same register and cells and stores one full native
round in the ordered finite schedule. The zero-count code stores one node.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution ClassicalRoutines.FirstAccepted.Direct

noncomputable section

/-- A width-and-count allowance for the actual stored code, including both selection arms. -/
def completedSizeLimit (N : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => 21 + initialBatchSizeLimit N + resetSizeLimit N +
      k * (14 + reusedBatchSizeLimit N + resetSizeLimit N)

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

private lemma optionalInto_size {execution : ExecutionModel} [BitWord.Selected execution]
    {ctx : RuntimeCtx execution.kind} {width : Nat}
    (read : CInputRef ctx (.option (.unsignedWord width))) (refs : Optional.Refs ctx width) :
    (Optional.into (model := execution) read refs).size = 9 := by
  simp only [Optional.into, ClassicalRoutines.FirstAccepted.Direct.into, pendingArm, copyBody,
    Circuit.circuit_ifBit_size, Circuit.circuit_seq_size, BitWord.instruction,
    Circuit.circuit_classical_size, Circuit.circuit_id_size]

private lemma select_size : (Retry.select base noQuantum N).size = 9 :=
  optionalInto_size (execution := model N)
    (.storage (Retry.factorRef base noQuantum N).toCStorageRef)
    (Retry.selectionRefs base noQuantum N)

private lemma slots_size :
    (Native.Retry.Slots.allocate (model := model N) base (modulusBits N)).size = 5 := rfl

private lemma pack_size : (Retry.pack base noQuantum N).size = 1 := rfl

private lemma finalReset_size_le : (finalReset base noQuantum N).size ≤ resetSizeLimit N :=
  resetBank_size_le (Batch.storageContext (Retry.callerContext base N) N)
    (Batch.storage_empty (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N) N

private lemma firstSelected_size_le :
    (firstSelected base noQuantum N modulus).size ≤ 16 + initialBatchSizeLimit N := by
  let caller := Retry.callerContext base N
  let empty := Retry.caller_empty base noQuantum N
  let entered := Native.Retry.Slots.allocate (model := model N) base (modulusBits N)
  let recovered := initialBatch caller empty N (retryModulus base N modulus)
  let selection := Retry.select base noQuantum N
  have allocated : entered.size = 5 := slots_size base N
  have attempted : recovered.size ≤ initialBatchSizeLimit N :=
    initialBatch_size_le caller empty N (retryModulus base N modulus)
  have selected : selection.size = 9 := select_size base noQuantum N
  calc
    _ = 1 + entered.size + (recovered.seq selection).size :=
      Circuit.circuit_seq_size entered (recovered.seq selection)
    _ = 1 + entered.size + (1 + recovered.size + selection.size) :=
      congrArg (1 + entered.size + ·) (Circuit.circuit_seq_size recovered selection)
    _ ≤ _ := by omega

private lemma nextSelected_size_le :
    (nextSelected base noQuantum N modulus).size ≤ 10 + reusedBatchSizeLimit N := by
  let caller := Retry.callerContext base N
  let empty := Retry.caller_empty base noQuantum N
  let recovered := reusedBatch caller empty N (retryModulus base N modulus)
  let selection := Retry.select base noQuantum N
  have attempted : recovered.size ≤ reusedBatchSizeLimit N :=
    reusedBatch_size_le caller empty N (retryModulus base N modulus)
  have selected : selection.size = 9 := select_size base noQuantum N
  calc
    _ = 1 + recovered.size + selection.size := Circuit.circuit_seq_size recovered selection
    _ ≤ _ := by omega

private lemma completion_size_le {pre post : RuntimeCtx .quantum}
    (selected : Circuit (model N) pre post) (pack reset : Circuit (model N) post post)
    (selectedCap resetCap : Nat) (selectedSize : selected.size ≤ selectedCap)
    (packSize : pack.size = 1) (resetSize : reset.size ≤ resetCap) :
    ((selected.seq pack).seq reset).size ≤ 3 + selectedCap + resetCap := by
  rw [Circuit.circuit_seq_size, Circuit.circuit_seq_size]
  omega

private lemma firstCompleted_size_le :
    (firstCompleted base noQuantum N modulus).size ≤
      19 + initialBatchSizeLimit N + resetSizeLimit N := by
  have bounded := completion_size_le N (firstSelected base noQuantum N modulus)
    (Retry.pack base noQuantum N) (finalReset base noQuantum N)
    (16 + initialBatchSizeLimit N) (resetSizeLimit N)
    (firstSelected_size_le base noQuantum N modulus) (pack_size base noQuantum N)
    (finalReset_size_le base noQuantum N)
  simpa only [firstCompleted, ← Nat.add_assoc] using bounded

private lemma nextCompleted_size_le :
    (nextCompleted base noQuantum N modulus).size ≤
      13 + reusedBatchSizeLimit N + resetSizeLimit N := by
  have bounded := completion_size_le N (nextSelected base noQuantum N modulus)
    (Retry.pack base noQuantum N) (finalReset base noQuantum N)
    (10 + reusedBatchSizeLimit N) (resetSizeLimit N)
    (nextSelected_size_le base noQuantum N modulus) (pack_size base noQuantum N)
    (finalReset_size_le base noQuantum N)
  simpa only [nextCompleted, ← Nat.add_assoc] using bounded

/-- The literal complete run has the independently calculated syntax allowance. -/
lemma completedRun_size_le (count : Nat) :
    (completedRun base noQuantum N modulus count).code.size ≤ completedSizeLimit N count := by
  cases count with
  | zero => exact le_rfl
  | succ count =>
    let head := firstCompleted base noQuantum N modulus
    let step := fun _ : Fin count => nextCompleted base noQuantum N modulus
    let tail := Circuit.forRange count step
    let nextCap := 13 + reusedBatchSizeLimit N + resetSizeLimit N
    have firstBound : head.size ≤ 19 + initialBatchSizeLimit N + resetSizeLimit N :=
      firstCompleted_size_le base noQuantum N modulus
    have calibrated : nextCap + 1 = 14 + reusedBatchSizeLimit N + resetSizeLimit N := by
      unfold nextCap
      omega
    have laterBound : tail.size ≤ 1 + count * (14 + reusedBatchSizeLimit N + resetSizeLimit N) :=
      (Circuit.forRange_size_le count nextCap step
        (fun _ => nextCompleted_size_le base noQuantum N modulus)).trans_eq
        (congrArg (fun cap => 1 + count * cap) calibrated)
    calc
      _ = 1 + head.size + tail.size := Circuit.circuit_seq_size head tail
      _ ≤ _ := by
        change 1 + head.size + tail.size ≤ 21 + initialBatchSizeLimit N + resetSizeLimit N +
          count * (14 + reusedBatchSizeLimit N + resetSizeLimit N)
        omega

/-- The actual entry with a borrowed modulus has the same width-and-count allowance. -/
lemma borrowedRun_size_le (count : Nat) :
    (borrowedRun base noQuantum N count).code.size ≤ completedSizeLimit N count :=
  completedRun_size_le (borrowedContext base N) (borrowedContext_empty base noQuantum N) N
    (borrowedModulus base N) count

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
