/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.RSA.Configuration
public import QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Batch
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Empty

/-! # One actual initializer and the original complete chronological RSA retry program -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution EkeraHastadStyle.Canonical

variable [configuration : Configuration]

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

/-- Allocate and load the one reusable bank from the actual borrowed modulus. -/
def prepareBank (count : Nat) :
    Circuit Model (callerContext base N count) (bankContext base noQuantum N count) :=
  ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.runtimePrepare
    (callerContext base N count) (caller_noQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) (frameModulus N count modulus)

/-- The actual positive program executes this prefix before its first measured member. -/
def firstMemberPrefix (laterCount : Nat) :
    Circuit Model base (bankContext base noQuantum N (laterCount + 1)) :=
  let count := laterCount + 1
  (allocate base N count).seq
    ((firstSource base N modulus laterCount).seq
      ((prepareBank base noQuantum N modulus count).seq
        (setupBatch base noQuantum N modulus count 0)))

/-- Allocate one bank and execute the original chronological configuration on stored data. -/
abbrev positiveStoredCode (laterCount : Nat) :
    Circuit Model base (bankContext base noQuantum N (laterCount + 1)) :=
  let count := laterCount + 1
  (firstMemberPrefix base noQuantum N modulus laterCount).seq
    (((members base noQuantum N modulus count 0).seq
        (recoverCode base noQuantum N modulus count 0)).seq
      ((Circuit.forRange laterCount (fun index =>
        nextBatchCode base noQuantum N modulus count index.succ)).seq
          (select base noQuantum N count)))

/-- The proved positive code is that same stored-input construction. -/
def positiveCode (_input : Input N) (laterCount : Nat) :
    Circuit Model base (bankContext base noQuantum N (laterCount + 1)) :=
  positiveStoredCode base noQuantum N modulus laterCount

/-- The actual positive output is the old final optional factor on the fixed reused bank. -/
def positiveStoredRun (laterCount : Nat) :
    AlgorithmRun Model base (bankContext base noQuantum N (laterCount + 1))
      (LatticeBatchRecoveryOutput.OutputShape N) :=
  ⟨positiveStoredCode base noQuantum N modulus laterCount,
    Output.all _ (.read (.storage (bankWrite noQuantum N (laterCount + 1)
      (Recycling.ClassicalFrame.selectedRef (operandContext base N) N
        (laterCount + 1))).toCStorageRef))⟩

/-- Original proof-side callers observe the same completed physical run. -/
def positiveRun (_input : Input N) (laterCount : Nat) :
    AlgorithmRun Model base (bankContext base noQuantum N (laterCount + 1))
      (LatticeBatchRecoveryOutput.OutputShape N) :=
  positiveStoredRun base noQuantum N modulus laterCount

/-- The actual zero-count case retains only the old optional factor without allocating a bank. -/
public def outputContext : Nat → RuntimeCtx .quantum
  | 0 => NativeRetryEmpty.context base N
  | laterCount + 1 => bankContext base noQuantum N (laterCount + 1)

/-- Runtime operations are supplied by actual references and the public size parameters. -/
def storedRun : (count : Nat) →
    AlgorithmRun Model base (outputContext base noQuantum N count)
      (LatticeBatchRecoveryOutput.OutputShape N)
  | 0 => NativeRetryEmpty.run base N
  | laterCount + 1 => positiveStoredRun base noQuantum N modulus laterCount

/-- The existing mathematical proof interface names the same actual stored-input run. -/
def run (_input : Input N) (count : Nat) :
    AlgorithmRun Model base (outputContext base noQuantum N count)
      (LatticeBatchRecoveryOutput.OutputShape N) :=
  storedRun base noQuantum N modulus count

lemma run_eq_storedRun (input : Input N) (count : Nat) :
    run base noQuantum N modulus input count = storedRun base noQuantum N modulus count := rfl

lemma run_zero (input : Input N) :
    run base noQuantum N modulus input 0 = NativeRetryEmpty.run base N := rfl

lemma output_listing (input : Input N) (count : Nat) :
    (run base noQuantum N modulus input count).output.listing =
      (outputContext base noQuantum N count).keys := by
  cases count <;> rfl

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
