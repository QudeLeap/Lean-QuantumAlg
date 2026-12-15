/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Source
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime
import all QuantumAlg.Components.Classical.FirstAccepted.Direct.Optional.Allocation
import all QuantumAlg.Core.Execution.Classical.Composition.Range
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial

/-!
# Actual chronological RSA batches on one reusable measured bank

Each batch draws once at its original precision, computes the paid target
once from the caller's modulus and the stored parameter, and executes all
configured members. The original fixed-batch recovery sees those actual
packed terminals and keeps its early-factor and first-success precedence.
-/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution ClassicalRoutines EkeraHastadStyle.Canonical

variable [configuration : Configuration]

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

private abbrev parameterRef (count : Nat) (batch : Fin count) :=
  Recycling.ClassicalFrame.parameterRef (operandContext base N) N count batch

private abbrev sampleRef (count : Nat) (batch : Fin count) :=
  Recycling.ClassicalFrame.sampleRef (operandContext base N) N count batch

private abbrev packedRef (count : Nat) (batch : Fin count) (index : Fin membersPerBatch) :=
  Recycling.ClassicalFrame.packedRef (operandContext base N) N count batch index

private abbrev factorRef (count : Nat) (batch : Fin count) :=
  Recycling.ClassicalFrame.factorRef (operandContext base N) N count batch

/-- The original first source is drawn before preparing any quantum bank. -/
def firstSource (laterCount : Nat) :
    Circuit Model (callerContext base N (laterCount + 1))
      (callerContext base N (laterCount + 1)) :=
  Source.draw N (frameModulus N (laterCount + 1) modulus)
    (parameterRef base N (laterCount + 1) 0) (sampleRef base N (laterCount + 1) 0)

/-- A later batch draws anew while keeping the same physical bank and real retained rows. -/
def nextSource (count : Nat) (batch : Fin count) :
    Circuit Model (bankContext base noQuantum N count) (bankContext base noQuantum N count) :=
  Source.draw N (bankInput noQuantum N count (frameModulus N count modulus))
    (bankWrite noQuantum N count (parameterRef base N count batch))
    (bankWrite noQuantum N count (sampleRef base N count batch))

/-- The paid setup overwrites all four shared cells from this batch's actual source. -/
def setupBatch (count : Nat) (batch : Fin count) :
    Circuit Model (bankContext base noQuantum N count) (bankContext base noQuantum N count) :=
  Trial.setup (bankInput noQuantum N count (frameModulus N count modulus))
    (FirstAccepted.cellRead (bankWrite noQuantum N count (parameterRef base N count batch)))
    (bankCells base noQuantum N count)

/-- Each actual member pays its native terminal packing and resets the same physical bank. -/
def member (count : Nat) (batch : Fin count) (index : Fin membersPerBatch) :
    Circuit Model (bankContext base noQuantum N count) (bankContext base noQuantum N count) :=
  let cells := frameCells base N count
  ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.round
    (callerContext base N count) (caller_noQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
    (FirstAccepted.cellRead cells.generator) (FirstAccepted.cellRead cells.target)
    (frameModulus N count modulus) (packedRef base N count batch index)

/-- The actual indexed loop executes all original configured members, including RSA-2048's 20. -/
def members (count : Nat) (batch : Fin count) :
    Circuit Model (bankContext base noQuantum N count) (bankContext base noQuantum N count) :=
  Circuit.forRange membersPerBatch (member base noQuantum N modulus count batch)

/-- The original recovery sees each actual paid terminal row of this batch. -/
def terminals (count : Nat) (batch : Fin count) :
    LatticePairRecoveryBatch.Terminals (bankContext base noQuantum N count) N
      configuration.additionalMembers :=
  fun index => FirstAccepted.cellRead (bankWrite noQuantum N count
    (packedRef base N count batch index))

/-- Recovery reads the actual sampled rows, sampled parameter and original caller modulus. -/
abbrev recoverCode (count : Nat) (batch : Fin count) :
    Circuit Model (bankContext base noQuantum N count) (bankContext base noQuantum N count) :=
  LatticeFixedBatchRecoveryMachine.runtimeCode (model := Model) (bankContext base noQuantum N count)
    (bankInput noQuantum N count (frameModulus N count modulus))
    (FirstAccepted.cellRead (bankWrite noQuantum N count (parameterRef base N count batch)))
    (terminals base noQuantum N count batch)
    (bankWrite noQuantum N count (factorRef base N count batch))

/-- Original early-factor precedence and conditional scan on the same held-modulus code. -/
def recover (_input : Input N) (count : Nat) (batch : Fin count) :
    Circuit Model (bankContext base noQuantum N count) (bankContext base noQuantum N count) :=
  recoverCode base noQuantum N modulus count batch

/-- Each complete batch runs the same setup, measured members, and paid recovery. -/
abbrev batchBodyCode (count : Nat) (batch : Fin count) :
    Circuit Model (bankContext base noQuantum N count) (bankContext base noQuantum N count) :=
  (setupBatch base noQuantum N modulus count batch).seq
    ((members base noQuantum N modulus count batch).seq
      (recoverCode base noQuantum N modulus count batch))

/-- Every batch executes all members before the original physical recovery and factor write. -/
def batchBody (_input : Input N) (count : Nat) (batch : Fin count) :
    Circuit Model (bankContext base noQuantum N count) (bankContext base noQuantum N count) :=
  batchBodyCode base noQuantum N modulus count batch

/-- A subsequent draw uses the same actual live physical frame. -/
abbrev nextBatchCode (count : Nat) (batch : Fin count) :
    Circuit Model (bankContext base noQuantum N count) (bankContext base noQuantum N count) :=
  (nextSource base noQuantum N modulus count batch).seq
    (batchBodyCode base noQuantum N modulus count batch)

/-- A subsequent source, all members, and recovery occupy the same already allocated bank. -/
def nextBatch (_input : Input N) (count : Nat) (batch : Fin count) :
    Circuit Model (bankContext base noQuantum N count) (bankContext base noQuantum N count) :=
  nextBatchCode base noQuantum N modulus count batch

/-- The final written option is the first actual present factor in chronological order. -/
def select (count : Nat) :
    Circuit Model (bankContext base noQuantum N count) (bankContext base noQuantum N count) :=
  FirstAccepted.Direct.Optional.Allocation.into (model := Model)
    (fun batch => FirstAccepted.cellRead (bankWrite noQuantum N count
      (factorRef base N count batch)))
    (bankWrite noQuantum N count
      (Recycling.ClassicalFrame.selectedRef (operandContext base N) N count))

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
