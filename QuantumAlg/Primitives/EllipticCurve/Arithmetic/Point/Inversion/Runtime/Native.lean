/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Normal
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Initial.Length.Write
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Layout

/-!
# Fixed original EEA words on the actual runtime point bank

All choices below use only the selected intrinsic width and the old capacity.
The normal selector is the original physical N wire. Work2 is oriented inside
the intrinsic body before its payload/tail injection into the larger frame.
The complete prepared runtime prefix and original window suffix stay resident.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Runtime

noncomputable section

open QuantumAlg EncodedBit GateSpec BinaryLabelEncoding Execution
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

/-- The original N-controlled native lowering, including the full intrinsic Work2 orientation. -/
def normalWord (width : Nat) (body : List (GateSpec (SharedEEA.encoding width))) :
    List (GateSpec (Frame.encoding width)) :=
  (((ControlledSourceWord.selectedGates width body).map
    (GateSpec.prodLeft (ControlledResidentFrame.savedEncoding width))).map
      (ControlledResidentFrame.layout width).placeGate).map
        (ControlledResidentNormal.layout width).placeGate

/-- Its exact all-label action uses the same original physical groupings. -/
def normalStep (width : Nat) (body : List (GateSpec (SharedEEA.encoding width))) :
    Frame.Raw width → Frame.Raw width :=
  (ControlledResidentNormal.layout width).step
    ((ControlledResidentFrame.layout width).step (fun state =>
      (((if state.1.2.1 then stepList body state.1.1.1 else state.1.1.1,
        state.1.1.2), state.1.2), state.2)))

lemma normalWord_step (width : Nat) (body : List (GateSpec (SharedEEA.encoding width)))
    (state : Frame.Raw width) :
    stepList (normalWord width body) state = normalStep width body state := by
  unfold normalWord
  erw [FullPlacement.placeGates_step]
  unfold FullPlacement.step
  erw [FullPlacement.placeGates_step]
  unfold FullPlacement.step
  erw [GateSpec.stepList_prodLeft, ControlledSourceWord.selectedGates_step]
  rfl

/-- Every complete intrinsic source/history and arbitrary C/W survives when the real N is false. -/
lemma normalStep_disabled (width : Nat) (body : List (GateSpec (SharedEEA.encoding width)))
    (state : Frame.Raw width) (disabled : state.2.2.1 = false) :
    normalStep width body state = state := by
  have selected :
      ((ControlledResidentFrame.layout width).grouping
        ((ControlledResidentNormal.layout width).grouping state)).1.2.1 = false := by
    rw [ControlledResidentFrame.layout_grouping, ControlledResidentNormal.layout_grouping]
    exact disabled
  unfold normalStep FullPlacement.step
  dsimp only
  rw [selected]
  change (ControlledResidentNormal.layout width).grouping.symm
    ((ControlledResidentFrame.layout width).grouping.symm
      ((ControlledResidentFrame.layout width).grouping
        ((ControlledResidentNormal.layout width).grouping state))) = state
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Exact intrinsic payload/tail/metadata injection beside the complete old capacity complement. -/
def capacityWord {width capacity : Nat} (within : width ≤ capacity)
    (body : List (GateSpec (SharedEEA.encoding width))) :
    List (GateSpec (Frame.encoding capacity)) :=
  ((normalWord width body).map
    (GateSpec.prodLeft (finIdentity (subsystem within).complementWidth))).map
      (full within).placeGate

lemma capacityWord_step {width capacity : Nat} (within : width ≤ capacity)
    (body : List (GateSpec (SharedEEA.encoding width))) (state : Frame.Raw capacity) :
    stepList (capacityWord within body) state =
      assemble within (normalStep width body (source within state)) (complement within state) := by
  unfold capacityWord
  erw [FullPlacement.placeGates_step]
  unfold FullPlacement.step
  erw [GateSpec.stepList_prodLeft, normalWord_step]
  rfl

lemma capacityWord_complement {width capacity : Nat} (within : width ≤ capacity)
    (body : List (GateSpec (SharedEEA.encoding width))) (state : Frame.Raw capacity) :
    complement within (stepList (capacityWord within body) state) = complement within state := by
  rw [capacityWord_step]
  change ((full within).grouping ((full within).grouping.symm
    (normalStep width body (source within state), complement within state))).2 =
      complement within state
  rw [Equiv.apply_symm_apply]

/-- The same actual word has the paid workspace prefix and complete original window suffix. -/
def bankWord {w width : Nat} (within : width ≤ w + 1)
    (body : List (GateSpec (SharedEEA.encoding width))) :
    List (GateSpec (RuntimeBank.prefixEncoding w)) :=
  ((capacityWord within body).map (GateSpec.prodLeft (RuntimeBank.suffixEncoding w))).map
    (GateSpec.prodRight (RuntimeWorkspace.encoding w))

lemma bankWord_step {w width : Nat} (within : width ≤ w + 1)
    (body : List (GateSpec (SharedEEA.encoding width))) (state : RuntimeBank.Prefix w) :
    stepList (bankWord within body) state =
      (state.1, (assemble within
        (normalStep width body (source within state.2.1))
        (complement within state.2.1), state.2.2)) := by
  unfold bankWord
  erw [GateSpec.stepList_prodRight, GateSpec.stepList_prodLeft, capacityWord_step]

/-- Every real runtime arithmetic workspace bit is retained by this original EEA stage. -/
lemma bankWord_workspace {w width : Nat} (within : width ≤ w + 1)
    (body : List (GateSpec (SharedEEA.encoding width))) (state : RuntimeBank.Prefix w) :
    (stepList (bankWord within body) state).1 = state.1 := by
  rw [bankWord_step]

/-- The complete address, digit and selector suffix remains physically present. -/
lemma bankWord_suffix {w width : Nat} (within : width ≤ w + 1)
    (body : List (GateSpec (SharedEEA.encoding width))) (state : RuntimeBank.Prefix w) :
    (stepList (bankWord within body) state).2.2 = state.2.2 := by
  rw [bankWord_step]

/-- The inactive full-capacity source, high words and complete bank remain arbitrary. -/
lemma bankWord_disabled {w width : Nat} (within : width ≤ w + 1)
    (body : List (GateSpec (SharedEEA.encoding width))) (state : RuntimeBank.Prefix w)
    (disabled : (source within state.2.1).2.2.1 = false) :
    stepList (bankWord within body) state = state := by
  rw [bankWord_step, normalStep_disabled width body _ disabled, assemble_source_complement]

/-- A genuine m-only stage from the original initialization computes the current divisor length. -/
def lengthWord {w width : Nat} (within : width ≤ w + 1) :=
  bankWord within (InitialLengthWrite.gates width)

/-- Actual native realization is phase-exact on every full-bank input label. -/
lemma bankWord_realizes {w width : Nat} (within : width ≤ w + 1)
    (body : List (GateSpec (SharedEEA.encoding width)))
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (RuntimeBank.prefixEncoding w)
      (programList (QubitLayout.canonical _) .empty (bankWord within body)) environment
      (stepList (bankWord within body)) :=
  realizesList (QubitLayout.canonical _) .empty _ environment

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Runtime
