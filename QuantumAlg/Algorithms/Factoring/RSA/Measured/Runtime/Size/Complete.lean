/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Size
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Batch.Size
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Frame.Size
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Source.Size
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Complete
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.StoredCode
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Resources

/-! # The complete actual runtime RSA program meets an independent static allowance -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution EkeraHastadStyle.Canonical ShortDLP.CompiledMAU.Recycling.Measured

noncomputable section

variable [configuration : Configuration]
  (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

private def sourceSize (N : Nat) : Nat := 96 * ShorStyle.Canonical.modulusBits N + 390

private def prepareSize (N : Nat) : Nat :=
  2 * (ShortDLP.CompiledMAU.Recycling.resultBits (shortLogBits N) (tradeoffBits N)
    + (arithmeticBits N - 2)) +
    if arithmeticBits N = 0 then 5 else 16

private def setupSize (N : Nat) : Nat := 18 * (arithmeticBits N + 1) + 20

/-- The configured entry allowance charges its single preparation and all stored batch bodies. -/
def codeSizeLimit (N : Nat) : Nat → Nat
  | 0 => 1
  | laterCount + 1 => positiveCodeSizeLimit laterCount
      (13 + (laterCount + 1) * (2 * membersPerBatch + 8))
      (sourceSize N) (prepareSize N) (setupSize N) (memberSizeLimit N)
      (LatticeFixedBatchRecoveryMachine.runtimeRecoverySizeLimit N configuration.additionalMembers)
      (10 * (laterCount + 1) + 6)

private lemma first_draw_size (laterCount : Nat) :
    (firstSource base N modulus laterCount).size = sourceSize N := by
  simp only [firstSource, Source.draw_size, sourceSize]

private lemma next_draw_size (count : Nat) (batch : Fin count) :
    (nextSource base noQuantum N modulus count batch).size = sourceSize N := by
  simp only [nextSource, Source.draw_size, sourceSize]

private lemma bank_preparation_size (count : Nat) :
    (prepareBank base noQuantum N modulus count).size = prepareSize N := by
  simp only [prepareBank,
    ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.runtimePrepare_size,
    prepareSize]

private lemma recovery_size_le (count : Nat) (batch : Fin count) :
    (recoverCode base noQuantum N modulus count batch).size ≤
      LatticeFixedBatchRecoveryMachine.runtimeRecoverySizeLimit N
        configuration.additionalMembers := by
  exact LatticeFixedBatchRecoveryMachine.runtimeCode_size_le _ _ _ _

private lemma positive_run_size_le (laterCount : Nat) :
    (positiveStoredRun base noQuantum N modulus laterCount).code.size ≤
      codeSizeLimit N (laterCount + 1) := by
  exact positiveStoredCode_size_le base noQuantum N modulus laterCount
    _ (sourceSize N) (prepareSize N) (setupSize N) (memberSizeLimit N) _ _
    { frame := (allocate_size base N _).le
      firstDraw := (first_draw_size base N modulus laterCount).le
      draw := fun index => (next_draw_size base noQuantum N modulus _ index.succ).le
      preparation := (bank_preparation_size base noQuantum N modulus _).le
      setup := fun batch => (setupBatch_size noQuantum modulus batch).le
      worker := fun batch index => member_size_le noQuantum modulus batch index
      recovery := fun batch => recovery_size_le base noQuantum N modulus _ batch
      selection := (select_size (base := base) (count := laterCount + 1) noQuantum (N := N)).le }

/-- Both the zero-count and positive actual runs meet the declared syntax budget. -/
lemma storedRun_code_size_le (count : Nat) :
    (storedRun base noQuantum N modulus count).code.size ≤ codeSizeLimit N count := by
  cases count with
  | zero => exact Nat.le_refl 1
  | succ later => exact positive_run_size_le base noQuantum N modulus later

/-- Existing proof-side callers inherit the unconditional bound by definitional equality. -/
lemma run_code_size_le (input : Input N) (count : Nat) :
    (run base noQuantum N modulus input count).code.size ≤ codeSizeLimit N count :=
  storedRun_code_size_le base noQuantum N modulus count

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
