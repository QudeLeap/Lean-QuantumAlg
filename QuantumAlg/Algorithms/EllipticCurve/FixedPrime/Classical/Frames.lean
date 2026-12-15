/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Trace.Resident
import all QuantumAlg.Core.Execution.Trace.Resident.Control
import all QuantumAlg.Core.Execution.Trace.Preparation
import all QuantumAlg.Core.Execution.Classical.Retained.Bounds
import all QuantumAlg.Core.Execution.Measurement.Cells.Bounds
import all QuantumAlg.Components.Gates.ClassicalMask.WordPair
import all QuantumAlg.Components.Gates.ClassicalMask.Input
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Prefix.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder.Space
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Space
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Prepared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Stored
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code

/-! # Retained and temporary classical cells in the fixed-prime retry -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve Gate.ClassicalMask
open PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Query.Sparse.Source Sampling Sampling.Recovery
open QuantumFourierTransform.Semiclassical.Window

attribute [local irreducible] Circuit.peakResidentSpace RuntimeCtx.residentSpace

def preparationBits (w s : Nat) :=
  SmallOrder.Preparation.additionalSpace .quantum w s
    (SmallOrder.Preparation.windowBaseCount s) .classicalBits

def drawBits (w s : Nat) := OffsetPoint.Runtime.scratchSpace .quantum w s .classicalBits

def checkerBits (w s : Nat) :=
  CandidateCheck.Native.Nearest.storedCheckerSpace .quantum w s .classicalBits

/-- The table bases survive every attempt, while each individual bank is lexical. -/
def preparedBits (w s : Nat) :=
  SmallOrder.Preparation.blankSpace .quantum w (SmallOrder.Preparation.windowBaseCount s)
    .classicalBits + SmallOrder.Prefix.retainedSpace .quantum s .classicalBits

def retainedBits (w s : Nat) := 2 * (s + 4) + 1 + preparedBits w s

def verifierBits (w s : Nat) :=
  ((verificationShapes w s).map (SpacePool.ofShape (kind := .quantum))).sum .classicalBits

def liveBits (w s : Nat) := verifierBits w s + retainedBits w s

def resultBits (s : Nat) :=
  SpacePool.ofShape (kind := .quantum) (retryOutputShape s) .classicalBits

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])

attribute [local irreducible] WindowTables.Outer.sharedShapes
  SmallOrder.Prefix.post SmallOrder.Prefix.retainedSpace

private lemma offsets_space (ctx : RuntimeCtx .quantum) (m : Nat) :
    (OffsetPoint.Runtime.Preparation.post ctx w m).residentSpace =
      SmallOrder.Preparation.blankSpace .quantum w m + ctx.residentSpace := by
  unfold OffsetPoint.Runtime.Preparation.post
  rw [RetainedCells.context_residentSpace, RuntimeCtx.residentSpace_addRetained]
  exact (add_assoc _ _ _).symm

private lemma prefix_space (m : Nat) :
    (Factory.Prepared.classicalCtx base w s m).residentSpace =
      (SmallOrder.Preparation.blankSpace .quantum w m +
        SmallOrder.Prefix.retainedSpace .quantum s) + base.residentSpace := by
  have raw := offsets_space w (SmallOrder.Prefix.post base s) m
  rw [SmallOrder.Prefix.post_residentSpace] at raw
  exact raw.trans (add_assoc _ _ _).symm

lemma prepared_bits :
    (chronologicalPreparedContext base w s empty).residentSpace .classicalBits =
      preparedBits w s + base.residentSpace .classicalBits := by
  unfold chronologicalPreparedContext Factory.Prepared.context
  rw [RuntimeCtx.residentSpace_addOwnedLayout]
  exact (Nat.zero_add _).trans (congrFun (prefix_space base w s _) .classicalBits)

private lemma measurement_bits (ctx : RuntimeCtx .quantum) (count : Nat) :
    (MeasurementCells.context ctx 2 count).residentSpace .classicalBits =
      count + ctx.residentSpace .classicalBits := by
  rw [MeasurementCells.context_residentSpace, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  have bit : SpacePool.ofShape (kind := .quantum) (.finite 2) .classicalBits = 1 := by rfl
  simp only [bit, Nat.cast_id, Nat.mul_one]

lemma retained_bits :
    (FirstBank base w s empty).residentSpace .classicalBits =
      retainedBits w s + base.residentSpace .classicalBits :=
  (measurement_bits (chronologicalPreparedContext base w s empty) (2 * (s + 4) + 1)).trans
    ((congrArg (_ + ·) (prepared_bits base w s empty)).trans (Nat.add_assoc _ _ _).symm)

lemma live_bits :
    (RetryContext base w s empty).residentSpace .classicalBits =
      liveBits w s + base.residentSpace .classicalBits := by
  change (verificationContext (FirstBank base w s empty) w s).residentSpace .classicalBits = _
  unfold verificationContext
  rw [RetainedCells.context_residentSpace]
  exact (congrArg (verifierBits w s + ·) (retained_bits base w s empty)).trans
    (Nat.add_assoc _ _ _).symm

lemma output_bits (ctx : RuntimeCtx .quantum) :
    (retryOutputContext ctx s).residentSpace .classicalBits =
      resultBits s + ctx.residentSpace .classicalBits := by
  unfold retryOutputContext
  rw [RuntimeCtx.residentSpace_addRetained]
  rfl

private lemma copies_bits (width : Nat) :
    ((copyShapes width).map (SpacePool.ofShape (kind := .quantum))).sum .classicalBits = width := by
  rw [copyShapes, List.ofFn_const, List.map_replicate, List.sum_replicate]
  rw [Pi.smul_apply, nsmul_eq_mul]
  exact Nat.mul_one _

private lemma load_peak {ctx : RuntimeCtx .quantum} {width : Nat}
    (bank : OwnedBank ctx) (physical : QubitLayout (encoding width).width)
    (positions : Fin (width + width) ↪ Fin bank.count)
    (placement : ∀ index, physical.toQuantum.wire ((Initialization.word width).bit index).wire =
      bank.layout.wire (positions index))
    (x y : CInputRef ctx (.unsignedWord width)) (services : ClassicalOracleModel) :
    (Initialization.Stored.code bank physical positions placement x y services).ClassicalBound
      (width + width + ctx.residentSpace .classicalBits) := by
  intro path
  exact (WordPair.code_peakResidentSpace_le bank physical (Initialization.word width)
    positions placement x y services path .classicalBits).trans_eq
      (congrArg (· + ctx.residentSpace .classicalBits) (copies_bits (width + width)))

lemma initial_load_peak {ctx : RuntimeCtx .quantum} {width : Nat}
    (physical : QubitLayout (encoding width).width) (key : StorageKey)
    (fresh : key ∉ ctx.keys) (free : List.Disjoint physical.toQuantum.identities ctx.physicalIdx)
    (x y : CInputRef ctx (.unsignedWord width)) (services : ClassicalOracleModel) :
    (Initialization.Prepared.code ctx width physical key fresh free x y services).ClassicalBound
      (width + width + (ctx.addOwnedLayout key physical.toQuantum fresh free).residentSpace
        .classicalBits) := by
  unfold Initialization.Prepared.code
  refine Circuit.ClassicalBound.seq ?_ (load_peak _ _ _ _ _ _ _)
  intro path
  have peak := Circuit.prepare_peakResidentSpace (gates := AlgorithmGate.model)
    (oracles := .empty) (operations := BitWord.model) (classicalOracles := services)
    ctx key physical.toQuantum fresh free path
  exact (congrArg (· .classicalBits) peak).trans_le (Nat.le_add_left _ _)

variable {w s}

lemma restart_peak {ctx : RuntimeCtx .quantum} (bank : OwnedBank ctx)
    (physical : QubitLayout (encoding w).width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (positions : Fin (w + w) ↪ Fin bank.count)
    (placement : ∀ index, physical.toQuantum.wire ((Initialization.word w).bit index).wire =
      bank.layout.wire (positions index))
    (input : CInputRef ctx (Input.shape w s))
    (raw : CWriteRef ctx (PointEquality.RawPointShape w))
    (resetResult : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel) :
    (restartSameBank bank physical same positions placement input raw resetResult
      services).ClassicalBound (max (drawBits w s) (w + w) +
        ctx.residentSpace .classicalBits) := by
  unfold restartSameBank fullBankReset
  refine Circuit.ClassicalBound.seq ?_ (.seq (.placed _ (Nat.le_add_left _ _))
    ((load_peak _ _ _ _ _ _ _).mono (Nat.add_le_add (le_max_right _ _) (Nat.le_refl _))))
  intro path
  exact (OffsetPoint.Runtime.into_resident_le (model := StoredWordInput.model services)
    input raw path .classicalBits).trans (Nat.add_le_add (le_max_left _ _) (Nat.le_refl _))

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}

lemma checker_peak (input : CInputRef ctx (Input.shape w s))
    (sample : CInputRef ctx (.fixedVector ((s + 4) + (s + 4)) (.finite 2)))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord (s + 4)))
    (reconstruction : CWriteRef ctx .bit)
    (scalarResult : CWriteRef ctx (PointShape w)) (accepted : CWriteRef ctx .bit) :
    (CandidateCheck.Native.Nearest.recoverAndVerifyStored
      (model := StoredWordInput.model services) input sample inverseSuccess candidate
      reconstruction scalarResult accepted).ClassicalBound
        (checkerBits w s + ctx.residentSpace .classicalBits) := by
  intro path
  have bound := CandidateCheck.Native.Nearest.stored_checker_space_le
    (model := StoredWordInput.model services) input sample inverseSuccess candidate
    reconstruction scalarResult accepted path
  exact bound.1 .classicalBits

lemma first_checker_peak (input : CInputRef ctx (Input.shape w s))
    (results : BitPosition (s + 4) → CWriteRef ctx (.finite 2)) :
    (verifyRetainedOutcomes services input results).ClassicalBound
      (checkerBits w s + (verificationContext ctx w s).residentSpace .classicalBits) := by
  unfold verifyRetainedOutcomes
  refine Circuit.ClassicalBound.seq ?_ (checker_peak _ _ _ _ _ _ _)
  intro path
  exact (RetainedCells.allocate_peakResidentSpace (model := StoredWordInput.model services)
    ctx (verificationShapes w s) path .classicalBits).trans (Nat.le_add_left _ _)

lemma pack_peak {ctx : RuntimeCtx .quantum} (services : ClassicalOracleModel)
    (ports : VerificationPorts ctx w s) :
    (packCheckedOutput services ports).ClassicalBound
      (resultBits s + ctx.residentSpace .classicalBits) := by
  rw [← output_bits s ctx]
  unfold packCheckedOutput
  refine Circuit.ClassicalBound.seq (.retain _ _ _ _) ?_
  intro path
  exact (congrArg (· .classicalBits) (Circuit.peakResidentSpace_classical
    (model := StoredWordInput.model services) (allowAllocation := true)
    (ctx := retryOutputContext ctx s) _ path)).le

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical
