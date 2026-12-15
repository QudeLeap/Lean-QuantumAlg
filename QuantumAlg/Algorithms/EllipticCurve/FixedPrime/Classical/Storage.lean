/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import Mathlib.Tactic.Ring
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Frames
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Hybrid
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Measured
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Affine
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Doubling
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Generic
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Infinity
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Affine.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Complete.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Doubling.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Generic.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder.Space
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Workspace
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Add.Bounds
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Sub.Bounds
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Preparation.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Sampler.Native
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Sampler.Native.Space
import all QuantumAlg.Components.Classical.EllipticCurve.PointEquality.Model
import all QuantumAlg.Components.Classical.EllipticCurve.PointEquality.Native
import all QuantumAlg.Components.Classical.EllipticCurve.PointEquality.Native.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Input
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Input.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Space
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Cutoff
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Output.Transfer
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Output.Transfer.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Prefix.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Finish
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Finish.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Input
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Input.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Space
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Program
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime.Space
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Space
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Preparation.Placement
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Scale
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.Preparation
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.Shared.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Width
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Fold
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection.Storage
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.Space
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Util.Classical.NumberTheory.Extended.ExactWidth

/-! # Closed bit counts for preparation and both retry continuations -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical.Storage

noncomputable section

open Execution ClassicalRoutines.EllipticCurve
open WindowTables Field.Native.Shared

attribute [local irreducible] ClassicalAlgorithms.NumberTheory.XGCD.executionCoefficientWidth

private lemma affine_at (w : Nat) :
    Add.Native.Runtime.affineActiveSpace .quantum w .classicalBits =
      17 * w + 36 := by
  change Nat.max (Outer.coefficientScratchSpace .quantum w .classicalBits)
    (Nat.max (5 * w + 1) (sharedSubScratchSpace .quantum w .classicalBits)) = _
  rw [Outer.coefficientScratchSpace_classicalBits_eq, sharedSubScratchSpace_classicalBits]
  simp only [Nat.max_eq_max]
  exact max_eq_left (max_le (by omega) (by omega))

private lemma affine_cells (w : Nat) :
    ((Add.Native.affineShapes w).map (SpacePool.ofShape (kind := .quantum))).sum
      .classicalBits = 8 * w + 1 := by
  simp [Add.Native.affineShapes, SpacePool.ofShape, CShape.bitWidth]
  omega

private lemma addition_closed (w : Nat) :
    Add.Native.Runtime.additionScratchSpace .quantum w .classicalBits = 36 * w + 42 := by
  have mult : ClassicalRoutines.Modular.NativePower.additionalSpace .quantum w .classicalBits =
      5 * w + 1 := rfl
  simp only [Add.Native.Runtime.additionScratchSpace, Add.Native.Runtime.additionActiveSpace,
    Add.Native.Runtime.caseMaximum, Add.Native.Runtime.additionArmSpace,
    Add.Native.Runtime.genericActiveSpace, Add.Native.Runtime.doublingActiveSpace,
    SpacePool.max, Pi.add_apply, affine_at, sharedSubScratchSpace_classicalBits,
    sharedAddScratchSpace_classicalBits, mult, affine_cells]
  simp [Add.Native.classifierShapes, Add.Native.genericShapes, Add.Native.doublingShapes,
    Add.Native.infinityShapes, PointEquality.RawPointShape,
    SpacePool.ofShape, Nat.max_eq_max, CShape.bitWidth]
  omega

private lemma scalar_closed (w : Nat) :
    ScalarMul.Native.Runtime.Input.scratchSpace .quantum w .classicalBits = 37 * w + 43 := by
  simp only [ScalarMul.Native.Runtime.Input.scratchSpace,
    ScalarMul.Native.Runtime.scalarScratchSpace, Pi.add_apply, SpacePool.max, addition_closed]
  simp [ScalarMul.Native.Runtime.Input.modulusShapes, Add.Native.infinityShapes,
    SpacePool.ofShape, CShape.bitWidth, Nat.max_eq_max]
  omega

private lemma draw_closed (w s : Nat) :
    OffsetPoint.Runtime.scratchSpace .quantum w s .classicalBits =
      2 * w + s + 1 + max (4 * s + 2) (37 * w + 43) := by
  simp only [OffsetPoint.Runtime.scratchSpace, OffsetPoint.Runtime.bodyScratchSpace,
    Pi.add_apply, SpacePool.max, scalar_closed]
  simp [OffsetPoint.Runtime.shapes, OffsetSampler.Native.scratchSpace,
    OffsetSampler.Native.shapes, SpacePool.ofShape, CShape.bitWidth, PointShape, Nat.max_eq_max]
  omega

private lemma prefix_closed (w s : Nat) :
    SmallOrder.Prefix.activeSpace .quantum w s .classicalBits =
      3 * w + s + 3 + max (36 * w + 42) (s + 4) := by
  simp only [SmallOrder.Prefix.activeSpace, SmallOrder.Scan.Input.scratchSpace,
    SmallOrder.Scan.scratchSpace, SmallOrder.Scan.bodyActiveSpace, SmallOrder.Scan.activeSpace,
    SpacePool.max, Pi.add_apply, addition_closed, SmallOrder.Scan.scratchShapes_classicalBits]
  simp [SmallOrder.Cutoff.scratchShapes, SmallOrder.Scan.Input.modulusShapes,
    PointEquality.Native.scratchShapes, PointEquality.RawPointShape, Add.Native.infinityShapes,
    SmallOrder.Scan.Finish.additionalSpace, SmallOrder.Scan.Finish.scratchShapes,
    SpacePool.ofShape, CShape.bitWidth, Nat.max_eq_max]
  omega

private lemma tables_closed (w h : Nat) :
    Outer.Preparation.Signed.Runtime.retainedSpace .quantum w h .classicalBits =
      30 * w + 39 + 2 * w * (2 * (h + 1)) := by
  change _ + Outer.sharedSpace .quantum w (2 * (h + 1)) .classicalBits = _
  rw [Outer.sharedSpace_classicalBits]
  simp only [Outer.Preparation.Signed.Runtime.additionalSpace, Pi.add_apply,
    Outer.coefficientScratchSpace_classicalBits_eq]
  simp [Outer.Preparation.Signed.scratchShapes, PointEquality.RawPointShape,
    SpacePool.ofShape, CShape.bitWidth]
  ring

open ClassicalRoutines.FiniteCyclicDLP ClassicalRoutines.NumberTheory.Checked.SignedReduction

private lemma recover_closed (t : Nat) :
    (((RawRecovery.Nearest.preparationShapes t).map
      (SpacePool.ofShape (kind := .quantum))).sum +
        RawRecovery.Native.singleExposureActiveSpace .quantum t) .classicalBits = 36 * t + 44 := by
  rw [CandidateCheck.Native.exposure_active, signedWidth_eq]
  simp [RawRecovery.Nearest.preparationShapes, RawRecovery.Native.preparationShapes,
    RawRecovery.Native.scaleDivisionShape, SpacePool.ofShape, CShape.bitWidth]
  omega

private lemma checker_closed (w s : Nat) :
    CandidateCheck.Native.Nearest.storedCheckerSpace .quantum w s .classicalBits =
      max (36 * (s + 4) + 44) (37 * w + 43) := by
  simp only [CandidateCheck.Native.Nearest.storedCheckerSpace, SpacePool.max, recover_closed,
    scalar_closed]
  simp [PointEquality.Native.scratchShapes, PointEquality.RawPointShape, SpacePool.ofShape,
    CShape.bitWidth, Nat.max_eq_max]
  omega

open PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Query.Sparse.Sequence.BankScopeProgramData Sampling
open EncodedBit.WindowLookup

variable (w s : Nat)

/-- Two streams, with the initial base followed by the sixteen-bit advances. -/
def rows : Nat := 2 * ((s + 3) / 16 + 1)

def draw : Nat := 2 * w + s + 1 + max (4 * s + 2) (37 * w + 43)

def checker : Nat := max (36 * (s + 4) + 44) (37 * w + 43)

/-- All table bases, the raw point, the decision, readout and verifier remain live. -/
def retained : Nat := 12 * w + 9 + 4 * (s + 4) + 2 * w * rows s

private def searchBits : Nat := 3 * w + s + 3 + max (36 * w + 42) (s + 4)

private def signedBits : Nat := 30 * w + 39 + 2 * w * rows s

def preparation : Nat :=
  max (searchBits w s) (max (draw w s) (signedBits w s) + (2 * w + 1)) + (s + 6)

/-- The storage rule also covers narrow words before imposing the prime-field hypotheses. -/
def window : Nat :=
  let extra := if w < 3 then w else ((w - 1).log2 - 1 + 3) * w
  5 * 65536 * w + max (17 * w + 36) (3 * w + 1 + extra)

def measured : Nat :=
  max (max (draw w s) (w + w)) (max (window w) (max (checker w s) (s + 5))) + retained w s

/-- Both order branches are stored. Zero attempts retain only the optional result. -/
def auxiliary : Nat → Nat
  | 0 => s + 5
  | _ + 1 => max (preparation w s) (max (retained w s + 2 * (s + 5)) (measured w s))

private lemma raw_point :
    SpacePool.ofShape (kind := .quantum) (PointEquality.RawPointShape w) .classicalBits =
      2 * w + 1 := by
  simp [SpacePool.ofShape, CShape.bitWidth]
  omega

lemma preparation_eq : preparationBits w s = preparation w s := by
  simp only [preparationBits, SmallOrder.Preparation.additionalSpace,
    OffsetPoint.Runtime.Preparation.additionalSpace, Pi.add_apply, SpacePool.max,
    SmallOrder.Prefix.retainedSpace_classicalBits, draw_closed, prefix_closed, tables_closed,
    raw_point, preparation, searchBits, signedBits, draw, rows,
    SmallOrder.Preparation.windowBaseCount, Nat.max_eq_max]

private lemma prepared :
    preparedBits w s = (8 + 2 * rows s) * w + 1 + (2 * w + 1) + (s + 6) := by
  change Outer.sharedSpace .quantum w (rows s) .classicalBits +
    SpacePool.ofShape (kind := .quantum) (PointEquality.RawPointShape w) .classicalBits +
    SmallOrder.Prefix.retainedSpace .quantum s .classicalBits = _
  exact congrArg₂ Nat.add (congrArg₂ Nat.add (Outer.sharedSpace_classicalBits _ _ _)
    (raw_point w)) (SmallOrder.Prefix.retainedSpace_classicalBits _ _)

private lemma verifier : verifierBits w s = 2 * w + (s + 4) + 4 := by
  simp [verifierBits, verificationShapes, PointShape, SpacePool.ofShape, CShape.bitWidth]
  omega

lemma live_eq : liveBits w s = retained w s := by
  simp only [liveBits, verifier, retainedBits, prepared, retained]
  ring

private lemma result : resultBits s = s + 5 := by
  simp [resultBits, SpacePool.ofShape, CShape.bitWidth]
  omega

private lemma scan_eq : scanBits w s = retained w s + 2 * (s + 5) := by
  simp only [scanBits, result, live_eq]
  simp [SmallOrder.Output.transferSpace, SmallOrder.Output.transferCells,
    SpacePool.ofShape, CShape.bitWidth]
  omega

private lemma window_eq : windowBits w = window w := by
  have selected := RuntimeTable.FixedInsertion.Word.selectedScratch_classical w
  unfold SpacePool.count RuntimeParity.Word.passes RuntimeParity.Word.rounds at selected
  simp only [windowBits, Outer.coefficientScratchSpace_classicalBits_eq, selected, window,
    show 2 * w + w = 3 * w by omega]
  split
  · rfl
  · rw [show w - 3 + 3 = w by omega]

lemma measured_eq : measuredBits w s (windowBits w) = measured w s := by
  simp only [measuredBits, liveScratch, drawBits, draw_closed, checkerBits, checker_closed,
    result, window_eq, live_eq, measured, checker, draw]

lemma auxiliary_eq (count : Nat) : auxiliaryBits w s count = auxiliary w s count := by
  cases count with
  | zero => exact result s
  | succ later =>
    simp only [auxiliaryBits, preparation_eq, scan_eq, measured_eq, auxiliary]

lemma resident_eq (count : Nat) :
    residentBits w s count = auxiliary w s count + (7 * w + s + 4) :=
  congrArg (· + (7 * w + s + 4)) (auxiliary_eq w s count)

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical.Storage
