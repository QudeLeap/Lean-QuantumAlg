/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Recovery
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Slots.State
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Context

/-!
# Fixed stored-operand code for the original completed EH schedule

The retained first-accepted selector, terminal reset and count-zero output
keep their original order and complete state interface. The real modulus
is read through the existing caller slot identities in every native batch.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

private abbrev retryModulus :
    CInputRef (Retry.callerContext base N) (.unsignedWord (arithmeticBits N + 1)) :=
  Retry.Slots.liftInput base (modulusBits N) modulus

private def finalReset : Circuit (model N) (Retry.context base noQuantum N)
    (Retry.context base noQuantum N) :=
  Declared.resetBank (Batch.storageContext (Retry.callerContext base N) N)
    (Batch.storage_empty (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N) N

/-- First completed batch and its actual first-accepted selector. -/
def firstSelected : Circuit (model N) base (Retry.context base noQuantum N) :=
  let first := initialBatch (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N
    (retryModulus base N modulus)
  .seq (Native.Retry.Slots.allocate (model := model N) base (modulusBits N))
    (.seq first (Retry.select base noQuantum N))

/-- Each following actual source draw and batch uses the same prior selector and physical bank. -/
def nextSelected : Circuit (model N) (Retry.context base noQuantum N)
    (Retry.context base noQuantum N) :=
  .seq (reusedBatch (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N
      (retryModulus base N modulus)) (Retry.select base noQuantum N)

/-- Actual first batch, selected-result packing and cleanup on the physical bank. -/
def firstCompleted : Circuit (model N) base (Retry.context base noQuantum N) :=
  .seq (.seq (firstSelected base noQuantum N modulus) (Retry.pack base noQuantum N))
    (finalReset base noQuantum N)

/-- Actual later batch, selected-result packing and cleanup on the same bank. -/
def nextCompleted : Circuit (model N) (Retry.context base noQuantum N)
    (Retry.context base noQuantum N) :=
  .seq (.seq (nextSelected base noQuantum N modulus) (Retry.pack base noQuantum N))
    (finalReset base noQuantum N)

/-- The original positive-count final optional factor and live bank are still exposed. -/
def completedPositiveRun (laterCount : Nat) :
    AlgorithmRun (model N) base (Retry.context base noQuantum N)
      (LatticeBatchRecoveryOutput.OutputShape N) where
  code := .seq (firstCompleted base noQuantum N modulus)
    (Circuit.forRange laterCount (fun _ => nextCompleted base noQuantum N modulus))
  output := Output.all (Retry.context base noQuantum N)
    (.read (.storage (Retry.factorRef base noQuantum N).toCStorageRef))

/-- The same actual old empty branch remains the zero public count. -/
def completedRun : (count : Nat) →
    AlgorithmRun (model N) base (Retry.Finite.context base noQuantum N count)
      (LatticeBatchRecoveryOutput.OutputShape N)
  | 0 =>
    { code := .retain (model := model N) base base.canonicalFreshKey
        (.option (.unsignedWord (modulusBits N))) base.canonicalFreshKey_fresh
      output := Output.all (Retry.Finite.zeroContext base N)
        (.read (.storage (Retry.Finite.zeroRef base N).toCStorageRef)) }
  | laterCount + 1 => completedPositiveRun base noQuantum N modulus laterCount

/-- Every original retained key stays visible after the complete positive run. -/
lemma completedPositiveRun_output_listing (laterCount : Nat) :
    (completedPositiveRun base noQuantum N modulus laterCount).output.listing =
      (Retry.context base noQuantum N).keys := rfl

/-- The actual external modulus is a caller-provided borrowed word. -/
abbrev borrowedContext : RuntimeCtx .quantum :=
  base.addBorrowedInput base.canonicalFreshKey (.unsignedWord (arithmeticBits N + 1))
    base.canonicalFreshKey_fresh

/-- Read the actual borrowed word from its fixed physical caller key. -/
def borrowedModulus : CInputRef (borrowedContext base N) (.unsignedWord (arithmeticBits N + 1)) :=
  .storage (CStorageRef.borrowedInputHead base base.canonicalFreshKey
    (.unsignedWord (arithmeticBits N + 1)) base.canonicalFreshKey_fresh)

include noQuantum in
private lemma borrowedContext_empty : (borrowedContext base N).quantumWires = [] :=
  (base.quantumWires_addBorrowedInput _ _ _).trans noQuantum

/-- The completed actual algorithm reads the borrowed modulus at every native use. -/
def borrowedRun (count : Nat) :
    AlgorithmRun (model N) (borrowedContext base N)
      (Retry.Finite.context (borrowedContext base N) (borrowedContext_empty base noQuantum N)
        N count)
      (LatticeBatchRecoveryOutput.OutputShape N) :=
  completedRun (borrowedContext base N) (borrowedContext_empty base noQuantum N)
    N (borrowedModulus base N) count

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
