/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Nearest
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Scalar
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Resources

/-! # Paid order scan, offset sampling and signed base preparation -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger

open Execution ClassicalAlgorithms.Modular
open QuantumAlg.ClassicalRoutines QuantumAlg.ClassicalRoutines.EllipticCurve
open WindowTables.Outer.Preparation.Signed

noncomputable section

private def literalCutoff : ResourcePool ClosedModel :=
  literalLoader 257 + (ResourcePool.singleton (label (.wordBinary .lessThan 257)) +
    ResourcePool.singleton (label (.bit .not)))

private def literalScanRound : ResourcePool ClosedModel :=
  literalEquality + (literalAddition + ResourcePool.singleton (label (.wordUnary .increment 256)))

private def literalScan : ResourcePool ClosedModel :=
  ResourcePool.singleton (label (.wordUnary .copy 257)) +
    ((literalLoader 256 + (ResourcePool.singleton (label (.bit .xor)) + literalInfinity)) +
      (ResourcePool.scale 1064961 literalScanRound +
        (ResourcePool.singleton (label (.wordResize 256 260)) +
          ResourcePool.singleton (label (.nominalEncoding (.packOption 260))))))

private lemma prefix_eq_literal :
    SmallOrder.Prefix.envelope ClosedModel 256 256 = literalCutoff + literalScan := by
  unfold SmallOrder.Prefix.envelope SmallOrder.Cutoff.envelope SmallOrder.Scan.Input.envelope
    SmallOrder.Scan.envelope SmallOrder.Scan.initializationEnvelope SmallOrder.Scan.roundEnvelope
  rw [loader_eq_literal, loader_eq_literal, point_comparison_eq_literal, addition_eq_literal,
    show SmallOrder.scanBound 256 = 1064961 by decide]
  rfl

private def literalUnpack : ResourcePool ClosedModel :=
  ResourcePool.singleton (label (.nominalEncoding (.unpackEllipticCurvePoint 256)))

private def literalSample : ResourcePool ClosedModel :=
  ResourcePool.ofList [label (.wordUnary .copy 257), label (.wordUnary .decrement 257)] +
    (ResourcePool.singleton (label (.randomBits 256)) +
      (literalLoader 256 + ResourcePool.ofList [label (.wordResize 256 257),
        label (.wordBinary .remainder 257), label (.wordUnary .increment 257),
        label (.wordResize 257 256)]))

private def literalOffset : ResourcePool ClosedModel :=
  literalSample + (literalScalar 256 + literalUnpack)

private lemma offset_eq_literal :
    OffsetPoint.Runtime.envelope ClosedModel 256 256 = literalOffset := by
  have decoded : TerminalDecode.envelope (model := ClosedModel) 256 = literalLoader 256 := by
    simp only [TerminalDecode.envelope, TerminalDecode.bitEnvelope, TerminalDecode.shiftEvent,
      TerminalDecode.incrementEvent, literalLoader, ResourcePool.ofCounts_cons,
      ResourcePool.ofCounts_nil, label, closed_coordinate, add_zero]
  unfold OffsetPoint.Runtime.envelope OffsetSampler.Native.envelope
  rw [decoded, scalar_eq_literal]
  rfl

private def literalFamily : ResourcePool ClosedModel :=
  ResourcePool.scale 2 (ResourcePool.singleton (label (.vector .write 34 256))) +
    ResourcePool.scale 16 (ResourcePool.scale 16
      (sumDoubles literalAdd coefficientLiteral literalMul literalSub
        (ResourcePool.singleton (label (.vector .write 34 256)))))

private def literalSigned : ResourcePool ClosedModel :=
  ResourcePool.ofList [label (.wordUnary .copy 257), label (.wordUnary .copy 256),
    label (.wordUnary .increment 256)] +
    (literalUnpack + (literalUnpack + (literalSub + (literalFamily + literalFamily))))

private lemma signed_double_eq :
    Runtime.doubleEnvelope ClosedModel 256 34 = doubleNativeEnvelope 256 34 := by
  unfold Runtime.doubleEnvelope Runtime.doubleSlotEnvelope doubleNativeEnvelope
  rw [Field.Native.Shared.sharedCoefficientEnvelope_eq_finite]
  exact sumDoubles_eq _ _ _ _ _

private lemma signed_eq_literal :
    Runtime.envelope ClosedModel 256 16 = literalSigned := by
  unfold Runtime.envelope Runtime.scopeEnvelope Runtime.pairedEnvelope Runtime.basesEnvelope
  rw [show 2 * (16 + 1) = 34 by rfl, signed_double_eq, doubleNativeEnvelope,
    sharedAdd_eq_literal, sharedSub_eq_literal, sharedMul_eq_literal, coefficient_eq_literal]
  rfl

private def literalPreparation : ResourcePool ClosedModel :=
  (literalCutoff + literalScan) + (literalOffset + literalSigned)

private lemma preparation_eq :
    SmallOrder.Preparation.envelope ClosedModel 256 256 16 = literalPreparation := by
  unfold SmallOrder.Preparation.envelope OffsetPoint.Runtime.Preparation.envelope
  rw [prefix_eq_literal, offset_eq_literal, signed_eq_literal]
  rfl

end

end QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger
