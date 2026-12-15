/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Recompute
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Input
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Word

/-!
# Actual full-mask multiplication feedback after the real reused forward

The original normal-control envelope restores its live E and retains the
complete inverse-X, saved product and zero numerator. The same paid feedback
operator therefore has precisely the original full-Y Walsh character beside
every Reference. The stored mask and actual native correction remain fixed.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section

open Execution (Store)
open EncodedBit.WindowLookup (encodedReferenceVector resultConstant)

private lemma enabled_word (capacity : Nat) (positive : 0 < capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) (port : WordPort) :
    port.value (Window.Enable.step capacity stream width bounded state).1 =
      port.value state.1 := by
  exact Window.Enable.step_word_of_disjoint capacity stream width bounded port
    (Phase.Enable.window_word_ne capacity positive port) state

private lemma enabled_normal (capacity : Nat)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (state : Window.Raw capacity) :
    (Frame.normalBit capacity).get
        (Window.Enable.step capacity stream width bounded state).1 =
      (Frame.normalBit capacity).get state.1 :=
  Window.Enable.step_other capacity stream width bounded (Window.Control.normalBit capacity)
    (Window.Control.flag_normal_ne capacity) state

private lemma enabled_arithmetic (capacity : Nat) (positive : 0 < capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) (index : Fin 3) :
    (arithmeticFlag capacity index).get
        (Window.Enable.step capacity stream width bounded state).1 =
      (arithmeticFlag capacity index).get state.1 := by
  apply Window.Enable.step_other capacity stream width bounded
    (Window.pointBit capacity (arithmeticFlag capacity index))
  rw [← Phase.Enable.window_flag capacity positive]
  exact Division.point_ne _ _ (Phase.Enable.arithmeticFlag_ne capacity positive index)

private lemma enabled_character (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (positive : 0 < capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (state : Window.Raw capacity) :
    Phase.Sparse.savedWord params within (Save.Inactive.Control.normal capacity).bit
        (Window.Enable.step capacity stream width bounded state).1 =
      Phase.Sparse.savedWord params within (Save.Inactive.Control.normal capacity).bit state.1 := by
  let after := Window.Enable.step capacity stream width bounded state
  have normal := enabled_normal capacity stream width bounded state
  have source := congrArg (Frame.Field.lowWord (Arithmetic.Sparse.width params))
    (enabled_word capacity positive stream width bounded state .work2)
  change Phase.Sparse.source params after.1 = Phase.Sparse.source params state.1 at source
  have multiplier := congrArg (Frame.Field.lowWord (Arithmetic.Sparse.width params))
    (enabled_word capacity positive stream width bounded state .work1)
  change Phase.Sparse.multiplier params after.1 = Phase.Sparse.multiplier params state.1
    at multiplier
  change (if (Frame.normalBit capacity).get after.1 then
    Phase.Sparse.extendedProduct params within after.1 else Frame.work1 after.1) =
      if (Frame.normalBit capacity).get state.1 then
        Phase.Sparse.extendedProduct params within state.1 else Frame.work1 state.1
  rw [normal]
  split_ifs
  · apply Fin.ext
    change ((Phase.Sparse.multiplier params after.1).val *
      (Phase.Sparse.source params after.1).val) % Arithmetic.Sparse.modulus params = _
    rw [multiplier, source]
    rfl
  · exact enabled_word capacity positive stream width bounded state .work1

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx) (data : Division.OrdinaryInput params capacity)
  {services : ClassicalOracleModel}

/-- The same actual stored-mask operator has exactly the original complete Y character. -/
lemma sparse_multiplication_active_phase_reference (selected : data.flags.2.1 = true)
    (tail : Window.Address × Window.Extra capacity)
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment) (store : Store ctx)
    {Reference : Register} (reference : Reference.Index) :
    let saved := product params data.within data.input data.numerator
    let current := Inversion.Call.clearedNormal (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
      saved
    let state := Window.Enable.step capacity physical.stream physical.width physical.widthBound
      (current, tail)
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor (physical.phaseOperator .multiplication environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (encodedReferenceVector (QubitLayout.canonical _) physical.sameWires state reference) =
      WalshHadamard.walshSign
        (resultConstant (store.read (.storage physical.results.mask.toCStorageRef)))
        data.numerator •
        encodedReferenceVector (QubitLayout.canonical _) physical.sameWires state reference := by
  intro saved current state
  have clean : Frame.numerator state.1 = 0 :=
    (enabled_word capacity data.capacity_pos physical.stream physical.width physical.widthBound
      (current, tail) .numerator).trans
      (Inversion.Call.reused_forward_cleared_numerator (Arithmetic.Sparse.modulus params) capacity
        data.intrinsicWithin data.input data.numerator data.flags data.low_positive data.low_bounded
        saved)
  have originalFlags := Inversion.Call.reused_forward_cleared_arithmeticFlags
    (Arithmetic.Sparse.modulus params) capacity data.intrinsicWithin data.input data.numerator
    data.flags data.low_positive data.low_bounded saved
  have flags : Phase.Sparse.FlagsClean state.1 := by
    intro index
    refine (enabled_arithmetic capacity data.capacity_pos physical.stream physical.width
      physical.widthBound (current, tail) index).trans ?_
    fin_cases index
    · exact originalFlags.1
    · exact originalFlags.2.1
    · exact originalFlags.2.2
  have source := congrArg (Frame.Field.lowWord (Arithmetic.Sparse.width params))
    (enabled_word capacity data.capacity_pos physical.stream physical.width physical.widthBound
      (current, tail) .work2)
  change Phase.Sparse.source params state.1 = Phase.Sparse.source params current at source
  have canonical : Arithmetic.Sparse.Canonical params (Phase.Sparse.source params state.1) := by
    rw [source]
    exact sparse_multiplication_cleared_source_canonical data
  have actual := Division.actual_phase_reference physical .multiplication separate environment
    store state clean flags (fun _ => canonical) reference
  have character : Phase.Sparse.savedWord params physical.within
      (physical.selector .multiplication).bit state.1 = data.numerator :=
    (enabled_character params physical.within data.capacity_pos physical.stream physical.width
      physical.widthBound (current, tail)).trans
      (sparse_multiplication_cleared_character data selected)
  rw [character] at actual
  exact actual


/-- False N uses the complete saved word, with no field promise on any payload or high bit. -/
lemma sparse_multiplication_inactive_phase_reference
    (state : Window.Raw capacity) (clean : Frame.numerator state.1 = 0)
    (flags : Phase.Sparse.FlagsClean state.1)
    (disabled : (Frame.normalBit capacity).get state.1 = false)
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment) (store : Store ctx)
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor (physical.phaseOperator .multiplication environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (encodedReferenceVector (QubitLayout.canonical _) physical.sameWires state reference) =
      WalshHadamard.walshSign
        (resultConstant (store.read (.storage physical.results.mask.toCStorageRef)))
        (Frame.work1 state.1) •
        encodedReferenceVector (QubitLayout.canonical _) physical.sameWires state reference := by
  have actual := Division.actual_phase_reference physical .multiplication separate environment
    store state clean flags (fun selected => by
      change (Frame.normalBit capacity).get state.1 = true at selected
      rw [disabled] at selected
      cases selected) reference
  have character : Phase.Sparse.savedWord params physical.within
      (physical.selector .multiplication).bit state.1 = Frame.work1 state.1 := by
    change (if (Frame.normalBit capacity).get state.1 then _ else _) = _
    rw [disabled]
    rfl
  rw [character] at actual
  exact actual

end

end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
