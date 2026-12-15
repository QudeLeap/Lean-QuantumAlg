/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Program
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Start
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Calibration
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Fraction
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Widths
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-! # The actual paid calibration feeds both selected loops -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution OrderPreparation.Runtime RetryController

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry}
    {left right caller : RuntimeCtx .quantum}
    {separate : RuntimeCtx.StorageDisjoint left right}
    {first : Bank left geometry.orderWidth} {second : Bank right geometry.orderWidth}

local notation "CountWidth" => countBits geometry.orderWidth
local notation "capacity" => retryCapacity geometry.orderWidth

/-- The actual paid count cell is passed to both loops without an independent count argument. -/
def paidRoundsInto (placement : BankPlacement separate first second caller)
    (inputs : Inputs geometry G caller)
    (sameWires : geometry.layout.wires = caller.quantumLayout.wires)
    (qubits : ∀ wire : Fin caller.systemCount, (caller.quantumLayout.wire wire).dimension = 2)
    (resetScratch : CWriteRef caller (.finite 2))
    (retry : Frame caller geometry.orderWidth geometry.phaseWidth)
    (slot : CWriteRef caller (.unsignedWord CountWidth)) (active : CWriteRef caller .bit)
    (slotDistinct : slot.key ≠ retry.count.key) (activeDistinct : active.key ≠ retry.count.key)
    (readouts : Fin capacity → Fin (geometry.phaseWidth + geometry.phaseWidth) → ZReadout caller)
    (samples : Fin capacity → CInputRef caller (sampleShape geometry))
    (output : CWriteRef caller (.option (.unsignedWord geometry.phaseWidth))) :
    Circuit (geometry.model G) caller caller :=
  let reads : RetryReads caller CountWidth :=
    ⟨.storage retry.count.toCStorageRef, slot, active,
      by simpa only [CInputRef.storageKeys, List.mem_singleton] using slotDistinct,
      by simpa only [CInputRef.storageKeys, List.mem_singleton] using activeDistinct⟩
  roundsInto placement inputs sameWires qubits resetScratch
    (RetryController.into (model := geometry.model G) inputs.order retry)
    reads capacity readouts samples output

/-- The original paid controller writes its chosen number into the actual count cell. -/
lemma paidCount_readback (inputs : Inputs geometry G caller) (source : KnownOrderProblem G)
    (nontrivial : source.order ≠ 1)
    (retry : Frame caller geometry.orderWidth geometry.phaseWidth)
    (store : Store caller) (bound : inputs.Matches store source)
    (service : (geometry.model G).HiddenState) (distinct : retry.keys.Nodup) :
    let result := RetryController.intoRecord (model := geometry.model G) inputs.order retry
      (store, service)
    (result.1.1.read (.storage retry.count.toCStorageRef)).toNat =
      cappedRetryCount source.order geometry.orderWidth geometry.phaseWidth ∧
      result.1.2 = service := by
  have sameOrder : groupWidth source = geometry.orderWidth :=
    congrArg Geometry.orderWidth bound.geometry_eq
  have samePhase : OrderPreparation.width source = geometry.phaseWidth :=
    congrArg Geometry.phaseWidth bound.geometry_eq
  have orderFits : source.order ≤ 2 ^ geometry.orderWidth := by
    rw [← sameOrder]
    exact order_le_groupCapacity source
  have phaseFits : source.order ≤ 2 ^ geometry.phaseWidth := by
    rw [← samePhase]
    exact OrderPreparation.order_le_capacity source
  have represented := fractionRecord_values (model := geometry.model G) inputs.order retry store
    distinct bound.order_eq source.order_pos orderFits phaseFits
  have ordered : cappedRetryNumerator source.order geometry.orderWidth ≤
      cappedRetryDenominator source.order geometry.orderWidth geometry.phaseWidth := by
    rw [← sameOrder, ← samePhase]
    exact cappedRetryNumerator_le_denominator source
  have passes : retryPasses (cappedRetryNumerator source.order geometry.orderWidth)
      (cappedRetryDenominator source.order geometry.orderWidth geometry.phaseWidth)
      (retryCapacity geometry.orderWidth) := by
    rw [← sameOrder, ← samePhase]
    exact cappedRetryCapacity_passes source nontrivial
  exact intoRecord_count_of_fraction (model := geometry.model G) inputs.order retry store
    service distinct represented.numeratorValue represented.denominatorValue represented.zeroValue
    ordered (denominator_fits source.order_pos orderFits) passes

private lemma retryPasses_mono {a b : Nat} {lo hi : Nat} (ordered : lo ≤ hi)
    (passed : retryPasses a b lo) : retryPasses a b hi := by
  induction hi, ordered using Nat.le_induction with
  | base => exact passed
  | succ index _ ih =>
    change 3 * (b - a) ^ (index + 1) ≤ b ^ (index + 1)
    rw [pow_succ, pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul ih (Nat.sub_le _ _)

private lemma integerRetryCount_eq_of_crossing {a b cap index : Nat}
    (positive : 0 < index) (within : index ≤ cap)
    (passed : retryPasses a b index) (previous : ¬ retryPasses a b (index - 1)) :
    integerRetryCount a b cap = index := by
  have exactSpec := integerRetryCount_spec a b cap (retryPasses_mono within passed)
  let actual := integerRetryCount a b cap
  have actualSpec : retryPasses a b actual ∧
      ∀ earlier < actual, ¬ retryPasses a b earlier := ⟨exactSpec.2.1, exactSpec.2.2⟩
  rcases lt_trichotomy actual index with earlier | equal | later
  · exact (previous (retryPasses_mono (by omega) actualSpec.1)).elim
  · exact equal
  · exact (actualSpec.2 index later passed).elim

/-- The exact comparators cross their threshold at different indices with the same capacity. -/
lemma common_capacity_retry_counts :
    cappedRetryCount 6 3 7 = 6000 ∧ cappedRetryCount 7 3 7 = 1469 := by
  have numeratorSix : cappedRetryNumerator 6 3 = 72 := by decide +kernel
  have denominatorSix : cappedRetryDenominator 6 3 7 = 393216 := by decide +kernel
  have numeratorSeven : cappedRetryNumerator 7 3 = 49 := by decide +kernel
  have denominatorSeven : cappedRetryDenominator 7 3 7 = 65536 := by decide +kernel
  constructor
  · rw [cappedRetryCount, numeratorSix, denominatorSix]
    apply integerRetryCount_eq_of_crossing (by decide) (by decide)
    · unfold retryPasses
      decide +kernel
    · unfold retryPasses
      decide +kernel
  · rw [cappedRetryCount, numeratorSeven, denominatorSeven]
    apply integerRetryCount_eq_of_crossing (by decide) (by decide)
    · unfold retryPasses
      decide +kernel
    · unfold retryPasses
      decide +kernel

/-- The same compiled controller reads different supplied orders through the same input
references and writes different concrete calibrated counts. -/
lemma paidCount_same_capacity_six_seven
    (inputs : Inputs ⟨3, 7⟩ G caller) (six seven : KnownOrderProblem G)
    (sixOrder : six.order = 6) (sevenOrder : seven.order = 7)
    (retry : Frame caller 3 7) (storeSix storeSeven : Store caller)
    (sixInputs : inputs.Matches storeSix six) (sevenInputs : inputs.Matches storeSeven seven)
    (service : ((⟨3, 7⟩ : Geometry).model G).HiddenState) (distinct : retry.keys.Nodup) :
    let program := RetryController.intoRecord (model := (⟨3, 7⟩ : Geometry).model G)
      inputs.order retry
    ((program (storeSix, service)).1.1.read (.storage retry.count.toCStorageRef)).toNat = 6000 ∧
    ((program (storeSeven, service)).1.1.read (.storage retry.count.toCStorageRef)).toNat = 1469 :=
  ⟨(paidCount_readback inputs six (by omega) retry storeSix sixInputs service distinct).1.trans
    (by simpa only [sixOrder] using common_capacity_retry_counts.1),
    (paidCount_readback inputs seven (by omega) retry storeSeven sevenInputs service
      distinct).1.trans
      (by simpa only [sevenOrder] using common_capacity_retry_counts.2)⟩

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
