/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.GateModel.Algorithm.Resources
import all QuantumAlg.Primitives.MAU.Addition.TTK.Placement.Size
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Boundary
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Size.Composition

/-! # Static size of the complete native EEA boundary -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel

noncomputable section

open EncodedBit LengthCoordinates NumberTheory.SharedEEA

private lemma constant_size (width : Nat) (field : Field) :
    SizeBound (LengthBoundary.constantProgram width field) 4 1 := by
  unfold LengthBoundary.constantProgram Word.xorConstantProgram
  exact (SizeBound.native_list _ _).enlarge_factor (by decide)

private lemma boundary_prepare (width : Nat) (field : Field) :
    SizeBound (LengthBoundary.prepareProgram width field) 4 19 :=
  SizeBound.seq (constant_size width field)
    (Addition.TTK.WordPlacement.subtractProgram_size_le (LengthBoundary.placement width field))

private lemma activation (width : Nat) : SizeBound (LengthClip.activationProgram width) 4 1 := by
  unfold LengthClip.activationProgram
  exact (SizeBound.native_list _ _).enlarge_factor (by decide)

private lemma difference_size (width length : Nat)
    (fits : length ≤ ScanMetadata.addressWidth width) :
    SizeBound (LengthDifference.program width length fits) 4 3 := by
  have native : SizeBound (Addition.TTK.overflowSubtractionProgram length) 4 1 :=
    (SizeBound.native_list _ _).enlarge_factor (by decide)
  exact SizeBound.subsystem (LengthDifference.subsystem width length fits) _ _ native

private lemma clip_prepare (width : Nat) (field : Field) :
    SizeBound (LengthClip.prepareProgram width field) 4 25 :=
  SizeBound.seq (boundary_prepare width field)
    (SizeBound.seq (activation width) (difference_size width _ _))

private lemma length_alignment (width : Nat) (field : Field) (first : Bool) :
    SizeBound (LengthAlignment.program width field first) 4 1 := by
  unfold LengthAlignment.program
  exact (SizeBound.native_list _ _).enlarge_factor (by decide)

private lemma length_encoder (width : Nat) (field : Field) (first : Bool) (height : Nat)
    (capacity : width + 3 ≤ 2 ^ height) (fits : height ≤ ScanMetadata.addressWidth width) :
    SizeBound (LengthEncoder.program width field first height capacity fits) 4 1 := by
  unfold LengthEncoder.program FirstOne.TestPolicy.encoderProgram
  exact (SizeBound.native_list _ _).enlarge_factor (by decide)

private lemma length_prepare (width : Nat) (field : Field) (first : Bool)
    (capacity : width + 3 ≤ 2 ^ ScanMetadata.addressWidth width) :
    SizeBound (LengthPrepare.program width field first capacity) 4 29 :=
  SizeBound.seq (length_alignment width field first)
    (SizeBound.seq (length_encoder width field first _ _ _) (clip_prepare width field))

private lemma length_copy (width : Nat) (poolFlag : Bool) (field : Field) :
    SizeBound (LengthCopy.program width poolFlag field) 2 1 := by
  unfold LengthCopy.program
  exact SizeBound.native_list _ _

private lemma length_write (width : Nat) (field : Field) (first : Bool)
    (capacity : width + 3 ≤ 2 ^ ScanMetadata.addressWidth width) :
    SizeBound (LengthRefreshWrite.program width field first capacity) 6 89 :=
  SizeBound.predicate (length_prepare width field first capacity)
    ((length_copy width _ field).enlarge_factor (by decide)) (by decide)

private lemma length_refresh (width : Nat)
    (capacity : width + 3 ≤ 2 ^ ScanMetadata.addressWidth width) :
    SizeBound (LengthRefresh.program width capacity) 6 359 :=
  SizeBound.seq (length_write width .coefficient false capacity)
    (SizeBound.seq (length_write width .coefficient true capacity)
      (SizeBound.seq (length_write width .divisor true capacity)
        (length_write width .divisor false capacity)))

private lemma exchange_size (width : Nat) : SizeBound (BoundaryExchange.program width) 6 2 := by
  unfold BoundaryExchange.program BoundaryExchange.sourceProgram
  exact SizeBound.at_prefix _ ((SizeBound.native_list _ _).enlarge_factor (by decide))

private lemma parity_size (width : Nat) : SizeBound (TerminalBoundary.parityProgram width) 6 2 := by
  unfold TerminalBoundary.parityProgram TerminalBoundary.paritySourceProgram
  exact SizeBound.at_prefix _ ((SizeBound.native_list _ _).enlarge_factor (by decide))

private lemma boundary_body (width : Nat) (enough : 2 ≤ width.size) :
    SizeBound (ControlledBoundaryBody.program width enough) 6 365 :=
  SizeBound.seq (exchange_size width)
    (SizeBound.seq (length_refresh width (TerminalBoundary.capacity width enough))
      (parity_size width))

private lemma predicate_size (width : Nat) (enough : 2 ≤ width.size) (inverse : Bool) :
    SizeBound (ControlledBoundary.predicateProgram width enough inverse) 6 1 := by
  unfold ControlledBoundary.predicateProgram ControlledSourceWord.program
  exact (SizeBound.native_list _ _).enlarge_factor (by decide)

private lemma boundary_size (width : Nat) (enough : 2 ≤ width.size) :
    SizeBound (ControlledBoundary.program width enough) 6 370 :=
  SizeBound.seq (predicate_size width enough false)
    (SizeBound.seq (SizeBound.at_prefix _ (boundary_body width enough))
      (predicate_size width enough true))

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel
