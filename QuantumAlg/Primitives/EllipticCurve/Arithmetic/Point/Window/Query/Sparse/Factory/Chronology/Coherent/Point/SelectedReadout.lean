/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Cleared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.SeedLabel.Clear

/-! # The selected original Point column and inverse return the next prefix with the same digit -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit EncodedBit.WindowLookup
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve Window.Source
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def liftSelectedReadout {P : Prop} (proof : P) : PLift P := PLift.up proof

private def SelectedReadoutLabelAgreement {capacity : Nat} (blank seeded : Raw capacity) :
    Prop :=
  blank.1.2 = seeded.1.2 ∧ blank.2.1 = seeded.2.1

private lemma selected_readout_label_agreement {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (input numerator nextInput nextNumerator : Fin (2 ^ capacity))
    (fields : Frame.Controls × Address) :
    let blank := sparse_blank_fields nextInput nextNumerator fields
    let seeded := sparse_seeded_fields physical input numerator fields
    SelectedReadoutLabelAgreement blank seeded := by
  intro blank seeded
  have flags : seeded.1.2 = blank.1.2 := Inversion.Normal.Readout.seeded_flags
    (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin input numerator fields.1
  exact ⟨flags.symm, rfl⟩

private def returned_digit_of_label_agreement {params : Arithmetic.Sparse.Parameters}
    {capacity totalBits width : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (bound : width ≤ 15) (ports : Ports ctx totalBits (width + 1))
    (blank seeded : Raw capacity)
    (placements : ∀ bit, ports.wires bit =
      physical.windowPlacement.position ((digitBit capacity stream width bound bit).wire))
    (same : SelectedReadoutLabelAgreement blank seeded) :=
  let digit := @same_returned_measurement_digit params capacity totalBits ctx physical stream
    width bound ports blank seeded placements same.1 same.2
  liftSelectedReadout digit

private def seed_and_blank_digit_eq {params : Arithmetic.Sparse.Parameters}
    {capacity totalBits width : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (bound : width ≤ 15) (ports : Ports ctx totalBits (width + 1))
    (placements : ∀ bit, ports.wires bit =
      physical.windowPlacement.position ((digitBit capacity stream width bound bit).wire))
    (input numerator nextInput nextNumerator : Fin (2 ^ capacity))
    (fields : Frame.Controls × Address) :=
  let blank := sparse_blank_fields nextInput nextNumerator fields
  let seeded := sparse_seeded_fields physical input numerator fields
  let agreement := @selected_readout_label_agreement params capacity ctx physical input numerator
    nextInput nextNumerator fields
  @returned_digit_of_label_agreement params capacity totalBits width ctx physical stream bound ports
    blank seeded placements agreement

private structure MeasuredSuccessorGeometry {Basis Digit : Type} (digit : Basis → Digit)
    (clear : Basis → Basis) (original successor terminal : Basis) : Prop where
  sameDigit : digit successor = digit original
  cleared : clear successor = terminal

private lemma measured_geometry_from_fields {Basis Ref Digit Fields : Type}
    (digit : Basis → Digit) (clear : Basis × Ref → Basis × Ref)
    (seeded blank : Fields → Basis) (normal : Fields → Prop)
    (original successor : Basis × Ref) (terminal : Basis)
    (positioned : ∃ fields, original.1 = seeded fields ∧ normal fields ∧
      clear (blank fields, original.2) = (terminal, original.2))
    (originalRef : successor.2 = original.2)
    (preserved : ∀ fields, original.1 = seeded fields → normal fields →
      successor.1 = blank fields)
    (untouched : ∀ fields, digit (blank fields) = digit (seeded fields)) :
    MeasuredSuccessorGeometry (fun entry => digit entry.1) clear original successor
      (terminal, original.2) := by
  obtain ⟨fields, selected, legal, cleared⟩ := positioned
  have blanked := preserved fields selected legal
  have sameDigit : digit successor.1 = digit original.1 := (congrArg digit blanked).trans
    ((untouched fields).trans (congrArg digit selected.symm))
  have physical : successor = (blank fields, original.2) := Prod.ext blanked originalRef
  have moved := congrArg clear physical
  have clearedLabel := Eq.trans moved cleared
  exact MeasuredSuccessorGeometry.mk sameDigit clearedLabel

private def next_original_affine_words {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth) :
    Fin (2 ^ capacity) × Fin (2 ^ capacity) :=
  let next := sparsePrefixAffine witness offset branch (position.val + 1)
  (coordinateWord witness.curve next.x, coordinateWord witness.curve next.y)

private def positioned_cleared_successor {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth totalBits width : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (bound : width ≤ 15) (ports : Ports ctx totalBits (width + 1))
    (placements : ∀ bit, ports.wires bit =
      physical.windowPlacement.position ((digitBit capacity stream width bound bit).wire))
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (Reference : Register) (original : (ctx.register.prod Reference).Index)
    (input numerator : Fin (2 ^ capacity))
    (same : SamePlacedSeedComplement physical ports input numerator original.1) :=
  let next := next_original_affine_words witness offset branch position
  let successor := chronologicalPointSuccessor physical witness offset branch position
    Reference original
  let terminal := Seed.basis physical (clearedPointLabel next.1 next.2)
  let digit (label : ctx.register.Index) := (bankCoordinates ports.wires ports.qubits label).1
  let clearing := (clear_selected_successor physical stream bound ports placements input numerator
    next.1 next.2 original.1 Reference original.2 same).down
  let retained := original_successor_blank_of_selected_seed physical witness offset branch
    position input numerator original.1
  let actualDigit := seed_and_blank_digit_eq physical stream bound ports placements input
    numerator next.1 next.2
  PLift.up (measured_geometry_from_fields digit (clearMeasuredDigit ports Reference)
    (placed_seeded_flags_address physical input numerator)
    (placed_blank_flags_address physical next.1 next.2) (fun fields => fields.1.2.1 = false)
    original successor terminal clearing rfl
    (fun fields seeded normal => (retained fields seeded normal).down)
    (fun fields => (actualDigit fields).down))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
