/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Remainder.Window
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Template.Window.Body.Resources
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Signed.Window.Body.Resources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Counts.Components
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Alignment.Parallel.Counts

/-! # Resources of the actual original-word low and signed arithmetic placement -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticAddress

noncomputable section

open EncodedBit NumberTheory.SharedEEA

/-- These exact P-256 native counts belong to the actual full metadata preparation. -/
lemma p256_remainderProgram_counts :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
        (remainderProgram 256 (by decide)).eventCost = 54 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
        (remainderProgram 256 (by decide)).eventCost = 132 := by
  rw [remainderProgram_toffoli_count, remainderProgram_cnot_count]
  decide

/-- P-256 duration follows the actual parallel native metadata dependencies. -/
lemma p256_remainderProgram_quantumTime_le :
    (remainderProgram 256 (by decide)).evaluatedEventDepth Resource.Event.quantumDuration ≤
      137 := by
  have actual := remainderProgram_quantumTime_le 256 (by decide) (by decide)
  have numeric : (Word.constantOneIndices (remainderConstant 256).toFin).length +
      3 * (5 * (ScanMetadata.addressWidth 256) - 5) = 137 := by decide
  exact numeric ▸ actual

/-- The actual remainder address preparation charges both set bits of its public constant. -/
lemma p256_remainderProgram_singleQubit_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (remainderProgram 256 (by decide)).eventCost = 2 := by
  simp only [remainderProgram, UnitaryCircuit.seq_eventCost, ResourcePool.count_add,
    subtractProgram_singleQubit_count, Nat.add_zero, constantProgram_singleQubit_count]
  decide

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticAddress

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticAlignment.Parallel

noncomputable section

open EncodedBit

/-- Original P-256 caps follow from the exact actual new-stage ledger. -/
lemma p256_pairProgram_counts_direct (field : ArithmeticGeometry.Field) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
        (pairProgram 256 field).eventCost ≤ 4662 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
        (pairProgram 256 field).eventCost ≤ 9324 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
        (pairProgram 256 field).eventCost = 0 := by
  have factors : PermutationBarrelParallel.exchangeCount (ArithmeticAlignment.permutation 256)
      (PermutationBarrel.binaryStages (256 : Nat).size) ≤ 2331 :=
    (PermutationBarrelParallel.binary_exchangeCount_le
      (controls := (256 : Nat).size) (ArithmeticAlignment.permutation 256)).trans_eq (by decide)
  have actual := pairProgram_counts_direct 256 field
  exact ⟨actual.1.le.trans (by omega), actual.2.1.le.trans (by omega), actual.2.2⟩

/-- The exact actual schedule meets the same independently stated P-256 duration cap. -/
lemma p256_pairProgram_quantumTime_direct (field : ArithmeticGeometry.Field) :
    (pairProgram 256 field).evaluatedEventDepth Resource.Event.quantumDuration ≤ 9324 := by
  have actual := pairProgram_counts_direct 256 field
  have scheduled := pairProgram_quantumTime_direct 256 field
  rw [← actual.2.1] at scheduled
  exact scheduled.trans_le (p256_pairProgram_counts_direct field).2.1

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticAlignment.Parallel

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.RemainderWindow

noncomputable section

open EncodedBit

/-- The actual placed toffoli coordinate retains both complete native arithmetic modes. -/
lemma p256_program_toffoli_count (signed : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (program 256 signed).eventCost = (if signed then 7839 else 6545) := by
  cases signed with
  | false => exact ArithmeticWindow.p256_program_toffoli_count
  | true => exact ArithmeticSignedWindow.p256_program_toffoli_count

/-- The actual placed cnot coordinate retains both complete native arithmetic modes. -/
lemma p256_program_cnot_count (signed : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (program 256 signed).eventCost = 3156 := by
  cases signed with
  | false => exact ArithmeticWindow.p256_program_cnot_count
  | true => exact ArithmeticSignedWindow.p256_program_cnot_count

/-- The actual placed singleQubit coordinate retains both complete native arithmetic modes. -/
lemma p256_program_singleQubit_count (signed : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (program 256 signed).eventCost = 3192 := by
  cases signed with
  | false => exact ArithmeticWindow.p256_program_single_count
  | true => exact ArithmeticSignedWindow.p256_program_single_count

/-- Default duration is the complete actual six-traversal native dependency duration. -/
lemma p256_program_quantumTime (signed : Bool) :
    (program 256 signed).evaluatedEventDepth Resource.Event.quantumDuration =
      (if signed then 14187 else 12893) := by
  cases signed with
  | false => exact ArithmeticWindow.p256_program_quantumTime
  | true => exact ArithmeticSignedWindow.p256_program_quantumTime

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.RemainderWindow
