/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Filter
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection.Labels
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Unlookup.Resources.Envelope

/-! # The fixed word query carries one paid decoder and two parity phases -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger

open Execution ClassicalAlgorithms.Modular
open QuantumAlg.ClassicalRoutines QuantumAlg.ClassicalRoutines.EllipticCurve
open EncodedBit.WindowLookup
open RuntimeTable.FixedInsertion.Word (queryEventBudget)
open RuntimeTable.WordPhase (scopePool preparationPool)
open RuntimeParity.Word
open RuntimeTable.FixedLookup (scopedCopyEnvelope)
open ResourcePool (filter_literalSingleton filter_literalScale)

noncomputable section

attribute [local instance] Classical.propDecidable

private lemma keep_operation (coordinate : Resource.ClassicalOpLabel) :
    (ResourcePool.singleton (label coordinate)).filter liveEvent =
      ResourcePool.singleton (label coordinate) :=
  keep_classical coordinate 1

private def packedMask (width : Nat) : ResourcePool ClosedModel :=
  ResourcePool.singleton (label (.nominalEncoding (.packFiniteBits width)))

private lemma resetWord_filter (width : Nat) :
    (measuredResetWordEnvelope .empty width).filter liveEvent = packedMask width := by
  simp only [measuredResetWordEnvelope, Multiset.filter_add, drop_gateEnvelope, drop_readoutScale,
    keep_classical, packedMask, label, zero_add, add_zero]

private lemma selectorFork_filter :
    (SelectorFrame.hybridForkEnvelope .empty BitWord.model .empty).filter liveEvent = 0 := by
  simp only [SelectorFrame.hybridForkEnvelope, Multiset.filter_add, drop_gateScale,
    dropGate, add_zero]

private lemma parity_passes : passes (256 - 3) = 6 := by decide

private def parityLiteral : ResourcePool ClosedModel :=
  (ResourcePool.singleton (label (.wordBinary .bitAnd 256)) +
    (ResourcePool.singleton (label (.wordUnary .shiftRight 256)) +
      ResourcePool.singleton (label (.wordBinary .bitXor 256))) +
    ResourcePool.scale 6 (ResourcePool.singleton (label (.wordBinary .quotient 256)) +
      ResourcePool.singleton (label (.wordBinary .bitXor 256)))) +
    (ResourcePool.singleton (label (.bit .copy)) + ResourcePool.singleton (label (.bit .xor)))

private def parityColumn : ResourcePool ClosedModel :=
  ResourcePool.ofList (Registers.events (oracles := .empty) (services := .empty) (256 - 3))

private lemma parity_literal : parityColumn = parityLiteral := by
  unfold parityColumn
  rw [RuntimeTable.FixedInsertion.Word.folded_labels]
  unfold RuntimeTable.FixedInsertion.Word.wordLabels
  rw [parity_passes]
  rfl

/-- Six quotient passes produce exactly 17 operations per actual parity computation. -/
private lemma parity_weight :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight parityColumn = 17 := by
  rw [parityColumn, Registers.events_classical_weight, parity_passes]

private lemma parity_filter : parityColumn.filter liveEvent = parityColumn := by
  simp only [parity_literal, parityLiteral, Multiset.filter_add, filter_literalScale,
    keep_operation]

private def seedLabels : ResourcePool ClosedModel :=
  ResourcePool.scale 6 (ResourcePool.singleton (label (.wordBinary .bitXor 256)) +
    ResourcePool.singleton (label (.wordUnary .increment 256))) +
    ResourcePool.scale 126 (ResourcePool.singleton (label (.wordUnary .shiftLeft 256)))

private def prepareLabels : ResourcePool ClosedModel :=
  ResourcePool.scale 256 (ResourcePool.singleton (label (.wordUnary .shiftLeft 256)) +
    ResourcePool.singleton (label (.wordUnary .increment 256))) + seedLabels

private lemma preparation_filter :
    (preparationPool (256 - 3) .empty).filter liveEvent = prepareLabels := by
  rw [RuntimeTable.FixedInsertion.Word.preparation_labels]
  have same : RuntimeTable.FixedInsertion.Word.prepareLabels (256 - 3) = prepareLabels := by
    unfold RuntimeTable.FixedInsertion.Word.prepareLabels
    rw [parity_passes]
    rfl
  rw [same]
  simp only [prepareLabels, seedLabels, Multiset.filter_add, filter_literalScale, keep_operation]

private def halfClassical (low high : Nat) : ResourcePool ClosedModel :=
  ResourcePool.scale (2 ^ high * 2 ^ low) parityColumn

private lemma row_filter (columns : Nat) :
    (RuntimeTable.WordPhase.envelope (256 - 3) .empty columns).filter liveEvent =
      ResourcePool.scale columns parityColumn := by
  change (ResourcePool.scale columns parityColumn +
    AlgorithmGate.gateEnvelope BitWord.model .empty 2 (2 * columns - 1) 0).filter liveEvent = _
  rw [Multiset.filter_add, filter_literalScale, parity_filter, drop_gateEnvelope, add_zero]

private lemma half_filter (low high : Nat) :
    (RuntimeTable.WordPhase.halfEnvelope (256 - 3) .empty low high).filter liveEvent =
      halfClassical low high := by
  unfold RuntimeTable.WordPhase.halfEnvelope halfClassical
  change (ResourcePool.scale (2 ^ high - 1)
    (SelectorFrame.hybridForkEnvelope .empty BitWord.model .empty) +
      ResourcePool.scale (2 ^ high)
        (RuntimeTable.WordPhase.envelope (256 - 3) .empty (2 ^ low))).filter liveEvent = _
  simp only [Multiset.filter_add, filter_literalScale, selectorFork_filter, row_filter]
  simp only [ResourcePool.scale, nsmul_zero, zero_add, smul_smul]

private lemma restoration_filter (low high : Nat) :
    (scopePool (256 - 3) .empty low high).filter liveEvent =
      prepareLabels + (halfClassical low high + halfClassical low high) := by
  simp only [scopePool, RuntimeTable.WordPhase.restorationEnvelope,
    RuntimeUnlookup.unaryEnvelope, RuntimeTable.WordPhase.phaseEnvelope,
    Multiset.filter_add, dropGate, drop_gateEnvelope, preparation_filter,
    half_filter, zero_add, add_zero]

private def queryAndPackingPool (high low : Nat) : ResourcePool ClosedModel :=
  ResourcePool.scale 6 (queryEventBudget (256 - 3) low high) +
    ResourcePool.scale 2 (measuredResetWordEnvelope .empty 256)

private def pointLabels (copies rows : Nat) : ResourcePool ClosedModel :=
  let half := ResourcePool.scale rows parityLiteral
  ResourcePool.scale 6 (ResourcePool.singleton (label (.bit .copy)) copies +
    (packedMask 256 + (prepareLabels + (half + half)))) + ResourcePool.scale 2 (packedMask 256)

private lemma query_labels (high low : Nat) :
    (queryAndPackingPool high low).filter liveEvent =
      pointLabels (2 * (2 ^ (high + low) * 256)) (2 ^ high * 2 ^ low) := by
  unfold queryAndPackingPool pointLabels queryEventBudget scopedCopyEnvelope
  simp only [show 256 - 3 + 3 = 256 by decide, Multiset.filter_add,
    filter_literalScale, keep_classical, label,
    resetWord_filter, restoration_filter, halfClassical, parity_literal]

end

end QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger
