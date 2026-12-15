/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Readout
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber.Set

/-!
# Actual EEA history retained by a complete physical saved-word update

The complete Work1 payload may change. Both original three-bit tails and
every other selected EEA register remain intact. High carrier payload bits
are outside the intrinsic subsystem, rather than part of a wider reversed
word. The whole physical pool and C/N/W also retain their original values.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call

noncomputable section

open QuantumAlg EncodedBit GateSpec
open EncodedBit.WindowLookup
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

/-- A complete physical saved payload, with every other original bit left in place. -/
def withSavedWord {capacity : Nat} (value : Fin (2 ^ capacity))
    (state : Frame.Raw capacity) : Frame.Raw capacity :=
  resultSetConstant (⟨WordPort.work1.bit capacity⟩ : Word (Frame.encoding capacity) capacity)
    value state

private lemma nonA_payload_ne {small capacity : Nat} (within : small ≤ capacity)
    (bit : EncodedBit (SharedEEA.encoding small)) (outside : small ≤ bit.wire.val)
    (index : Fin capacity) :
    (Frame.work1Bit capacity index).wire ≠
      (carrierBit within (ControlledResidentReuse.WidthPlacement.registerBit small bit)).wire := by
  intro same
  by_cases low : index.val < small
  · have lens := Readout.A_lens within ⟨index.val, low⟩
    have sourceWire := (frameWires within).injective
      ((congrArg EncodedBit.wire lens).trans same)
    have position := congrArg Fin.val sourceWire
    change index.val = bit.wire.val at position
    omega
  · exact Normal.Readout.Wires.first_high_outside within index (by omega)
      ⟨(ControlledResidentReuse.WidthPlacement.registerBit small bit).wire, same.symm⟩

/-- Every genuine non-A EEA coordinate survives, including both complete three-bit tails. -/
lemma withSavedWord_register_other {small capacity : Nat} (within : small ≤ capacity)
    (value : Fin (2 ^ capacity)) (state : Frame.Raw capacity)
    (bit : EncodedBit (SharedEEA.encoding small)) (outside : small ≤ bit.wire.val) :
    (carrierBit within (ControlledResidentReuse.WidthPlacement.registerBit small bit)).get
        (withSavedWord value state) =
      (carrierBit within (ControlledResidentReuse.WidthPlacement.registerBit small bit)).get
        state :=
  resultSetConstant_observed _ value _ (nonA_payload_ne within bit outside) state

/-- Saving the payload retains the entire physical pool and the independent C/N/W tuple. -/
lemma withSavedWord_pool_flags {capacity : Nat} (value : Fin (2 ^ capacity))
    (state : Frame.Raw capacity) :
    ((withSavedWord value state).1.1.2, (withSavedWord value state).2) =
      (state.1.1.2, state.2) := by
  unfold withSavedWord resultSetConstant Word.xorConstantStep
  apply GateSpec.stepList_preserves_of_targetFlipPreserves
    (project := fun point : Frame.Raw capacity => (point.1.1.2, point.2))
  intro gate member
  rw [Word.xorConstantGates] at member
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
  intro original
  rfl

/-- The actual saved label has exactly the same independent control tuple. -/
lemma withSavedWord_flags {capacity : Nat} (value : Fin (2 ^ capacity))
    (state : Frame.Raw capacity) : (withSavedWord value state).2 = state.2 :=
  congrArg (fun retained : Pool capacity × Frame.Controls => retained.2)
    (withSavedWord_pool_flags value state)

/-- The same selected pool is clean after saving, without constraining its complement. -/
lemma withSavedWord_clean {small capacity : Nat} (within : small ≤ capacity)
    (value : Fin (2 ^ capacity)) (state : Frame.Raw capacity)
    (clean : SelectedCleanPool within state) :
    SelectedCleanPool within (withSavedWord value state) := by
  have pool : (withSavedWord value state).1.1.2 = state.1.1.2 :=
    congrArg (fun retained : Pool capacity × Frame.Controls => retained.1)
      (withSavedWord_pool_flags value state)
  constructor
  · intro index
    rw [pool]
    exact clean.address index
  · intro index
    rw [pool]
    exact clean.prefixWord index
  · rw [pool]
    exact clean.conjunction

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call
