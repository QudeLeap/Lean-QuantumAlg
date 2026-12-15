/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Table.Basis
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.Shared.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.NormalizedRecovery.Native.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.EventLedger
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.RawEngine.EventLedger

/-! # Checked nearest recovery at the borrowed 257-bit order -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger

open Execution ClassicalAlgorithms.Modular
open QuantumAlg.ClassicalRoutines QuantumAlg.ClassicalRoutines.EllipticCurve
open FiniteCyclicDLP.RawRecovery.Native FiniteCyclicDLP.RawRecovery.Nearest
open NumberTheory.Checked.SignedReduction.Native (signedReductionLedger)

noncomputable section

private def literalLoader (width : Nat) : ResourcePool ClosedModel :=
  ResourcePool.scale width (ResourcePool.ofCounts [
    (label (.wordUnary .shiftLeft width), 1), (label (.wordUnary .increment width), 1)])

private lemma loader_eq_literal (width : Nat) :
    ConstantWord.envelope ClosedModel width = literalLoader width := by
  simp only [ConstantWord.envelope, ConstantWord.bitEnvelope, ConstantWord.shiftEvent,
    ConstantWord.incrementEvent, literalLoader, label, closed_coordinate,
    ResourcePool.ofCounts_cons, ResourcePool.ofCounts_nil, add_zero]

private def decodeLiteral520 : ResourcePool ClosedModel :=
  ResourcePool.singleton (label (.nominalEncoding (.packFiniteBits 520))) + literalLoader 520

private lemma decode_eq_literal :
    measuredDecodeEnvelope (model := ClosedModel) 520 = decodeLiteral520 := by
  simp only [measuredDecodeEnvelope, measuredPackEvent, TerminalDecode.envelope,
    TerminalDecode.bitEnvelope, TerminalDecode.shiftEvent, TerminalDecode.incrementEvent,
    decodeLiteral520, literalLoader, ResourcePool.ofCounts_cons, ResourcePool.ofCounts_nil,
    label, closed_coordinate, add_zero]

private def splitLiteral260 : ResourcePool ClosedModel :=
  ResourcePool.singleton (label (.wordResize 520 260)) +
    (ResourcePool.scale 260 (ResourcePool.singleton (label (.wordUnary .shiftRight 520))) +
      ResourcePool.singleton (label (.wordResize 520 260)))

private lemma split_eq_literal :
    ResourcePool.ofList (Word.Split.splitTrace (model := ClosedModel) 260 260) =
      splitLiteral260 := by
  simp only [Word.Split.splitTrace, Word.Split.shiftTrace, splitLiteral260,
    ResourcePool.ofList_append, ResourcePool.ofList_cons, ResourcePool.ofList_nil,
    ResourcePool.ofList_replicate, label, closed_coordinate, add_zero]

private def seedLiteral260 : ResourcePool ClosedModel :=
  ResourcePool.singleton (label (.wordUnary .increment 261)) +
    ResourcePool.scale 260 (ResourcePool.singleton (label (.wordUnary .shiftLeft 261)))

private lemma seed_eq_literal :
    ResourcePool.ofList (preparationSeedEvents ClosedModel 260) = seedLiteral260 := by
  simp only [preparationSeedEvents, Word.PowerOfTwo.shiftTrace, seedLiteral260,
    ResourcePool.ofList_append, ResourcePool.ofList_cons, ResourcePool.ofList_nil,
    ResourcePool.ofList_replicate, label, closed_coordinate, add_zero]

private def scaleLiteral260 : ResourcePool ClosedModel :=
  ResourcePool.ofList [label (.mulFull 260 261), label (.wordResize 261 521),
    label (.wordUnary .shiftRight 521), label (.wordBinary .add 521),
    label (.divRem 521 261), label (.divRem 521 261), label (.wordResize 261 260)]

private lemma scale_eq_literal :
    ResourcePool.ofList
      (FiniteCyclicDLP.RawRecovery.Nearest.scaleBodyEvents (model := ClosedModel) 260) =
        scaleLiteral260 := rfl

private def preparationFinalLiteral260 : ResourcePool ClosedModel :=
  ResourcePool.ofList [label (.wordResize 261 260)] +
    ResourcePool.max (ResourcePool.ofList [label (.wordBinary .equal 260),
      label (.wordUnary .copy 260)]) (ResourcePool.ofList [label (.wordBinary .equal 260),
      label (.wordBinary .sub 260)])

private lemma preparationFinal_eq_literal :
    preparationFinalEnvelope ClosedModel 260 = preparationFinalLiteral260 := rfl

private def preparationLiteral260 : ResourcePool ClosedModel :=
  ((decodeLiteral520 + splitLiteral260) +
    (ResourcePool.ofList [label (.wordResize 257 261)] + seedLiteral260)) +
    ((scaleLiteral260 + scaleLiteral260) + preparationFinalLiteral260)

private lemma preparation_eq_literal :
    Shared.preparationEnvelope ClosedModel 257 260 = preparationLiteral260 := by
  simp only [Shared.preparationEnvelope, preparationLiteral260, decode_eq_literal,
    split_eq_literal, label, closed_coordinate, seed_eq_literal, scale_eq_literal,
    preparationFinal_eq_literal, Nat.reduceAdd]

private def rawInitializationLiteral261 : ResourcePool ClosedModel :=
  ResourcePool.ofCounts [(label (.wordUnary .copy 261), 2),
    (label (.wordUnary .increment 263), 2), (label (.wordBinary .equal 261), 1),
    (label (.bit .not), 1)]

private def rawStepLiteral261 : ResourcePool ClosedModel :=
  ResourcePool.ofCounts [(label (.divRem 261 261), 1), (label (.wordResize 261 263), 1),
    (label (.wordBinary .mulLow 263), 2), (label (.wordBinary .sub 263), 2),
    (label (.wordUnary .copy 263), 4), (label (.wordUnary .copy 261), 2),
    (label (.wordBinary .equal 261), 1), (label (.bit .not), 1)]

private def rawOutputLiteral261 : ResourcePool ClosedModel :=
  ResourcePool.ofCounts [(label (.wordUnary .copy 261), 1), (label (.wordUnary .copy 263), 2)]

private def correctionMagnitudeLabels260 : List (Resource.Event ClosedModel × Nat) :=
  [(label (.wordUnary .complement 263), 2),
    (label (.wordUnary .shiftRight 263), 1), (label (.wordUnary .increment 263), 2),
    (label (.wordBinary .lessThan 263), 1), (label (.bit .not), 1),
    (label (.wordUnary .copy 263), 1)]

private def correctionReductionLabels260 : List (Resource.Event ClosedModel × Nat) :=
  [(label (.divRem 263 261), 1), (label (.wordResize 261 260), 2), (label (.wordResize 260 261), 1),
    (label (.wordBinary .sub 261), 1), (label (.divRem 261 261), 1),
    (label (.wordUnary .copy 260), 1)]

private def signedCorrectionLiteral260 : ResourcePool ClosedModel :=
  ResourcePool.ofCounts (correctionMagnitudeLabels260 ++ correctionReductionLabels260)

private def rawLiteral260 : ResourcePool ClosedModel :=
  rawInitializationLiteral261 + (ResourcePool.scale 523 rawStepLiteral261 + rawOutputLiteral261)

private lemma raw_init_eq_literal261 :
    NumberTheory.XGCD.Native.initializationLedger ClosedModel 261 263 =
      rawInitializationLiteral261 := rfl

private lemma raw_step_eq_literal261 :
    NumberTheory.XGCD.Native.activeLedger ClosedModel 261 263 = rawStepLiteral261 := rfl

private lemma raw_output_eq_literal261 :
    NumberTheory.XGCD.Native.outputLedger ClosedModel 261 263 = rawOutputLiteral261 := rfl

private lemma raw_eq_literal :
    NumberTheory.XGCD.Native.rawEnvelope ClosedModel (260 + 1) = rawLiteral260 := by
  rw [NumberTheory.XGCD.Native.widened_raw_event_ledger]
  rfl

private lemma correction260_eq_literal :
    signedReductionLedger ClosedModel 260 = signedCorrectionLiteral260 := by
  simp only [signedReductionLedger, signedCorrectionLiteral260, correctionMagnitudeLabels260,
    correctionReductionLabels260, List.cons_append, List.nil_append,
    NumberTheory.XGCD.Native.nativeEvent, label, closed_coordinate, Nat.reduceAdd]

private def inverseLiteral260 : ResourcePool ClosedModel :=
  ResourcePool.ofList [label (.wordUnary .copy 261)] +
    ((ResourcePool.ofList [label (.wordResize 260 261)] + rawLiteral260) +
    (ResourcePool.ofList [label (.wordUnary .increment 261), label (.wordBinary .equal 261)] +
      signedCorrectionLiteral260))

private lemma pool_max_zero (pool : ResourcePool ClosedModel) : ResourcePool.max pool 0 = pool := by
  apply Multiset.ext.mpr
  intro event
  change ResourcePool.count event _ = ResourcePool.count event _
  simp only [ResourcePool.count_max, ResourcePool.count_zero, Nat.max_zero]

private lemma inverse_eq_literal :
    NumberTheory.Checked.Native.Shared.checkedInverseEnvelope ClosedModel 260 =
      inverseLiteral260 := by
  unfold NumberTheory.Checked.Native.Shared.checkedInverseEnvelope inverseLiteral260
    NumberTheory.Checked.Native.checkedSelectionEnvelope
  rw [raw_eq_literal, NumberTheory.Checked.SignedReduction.Native.signed_reduction_event_ledger,
    pool_max_zero, correction260_eq_literal]
  rfl

private def normalizedResultLiteral260 : ResourcePool ClosedModel :=
  ResourcePool.ofList [label (.mulFull 260 260), label (.divRem 520 261),
    label (.wordResize 261 260), label (.mulFull 260 260), label (.divRem 520 261),
    label (.wordResize 261 260), label (.wordBinary .equal 260), label (.nominalEncoding
      (.packProduct 260 1))]

private def copiedResultLiteral260 : ResourcePool ClosedModel :=
  ResourcePool.ofList [label (.bit .copy), label (.wordUnary .copy 260), label (.bit .copy)]

private def selectedLiteral260 : ResourcePool ClosedModel :=
  normalizedResultLiteral260 + copiedResultLiteral260

private lemma recovery_result_eq_literal260 :
    ResourcePool.ofList (FiniteCyclicDLP.NormalizedRecovery.Native.recoveryEvents ClosedModel 260) =
      normalizedResultLiteral260 := rfl

private lemma exposure_copies_eq_literal260 :
    ResourcePool.ofList (exposureCopyEvents ClosedModel 260) = copiedResultLiteral260 := rfl

private lemma selected_eq_literal :
    ResourcePool.ofList (selectedExposureEvents ClosedModel 260 true) = selectedLiteral260 := by
  change ResourcePool.ofList
    (FiniteCyclicDLP.NormalizedRecovery.Native.recoveryEvents ClosedModel 260 ++
    exposureCopyEvents ClosedModel 260) = selectedLiteral260
  simp only [selectedLiteral260, ResourcePool.ofList_append, recovery_result_eq_literal260,
    exposure_copies_eq_literal260]

/-- The native labels of the actual 260-bit preparation, inverse and result exposure. -/
def literalNearestExposure : ResourcePool ClosedModel :=
  preparationLiteral260 + (inverseLiteral260 + selectedLiteral260)

private lemma nearest_exposure_eq_literal :
    Shared.singleExposureEnvelope ClosedModel 257 260 = literalNearestExposure := by
  unfold Shared.singleExposureEnvelope Shared.checkedExposureEnvelope literalNearestExposure
  rw [preparation_eq_literal, inverse_eq_literal, selected_eq_literal]

end

end QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger
