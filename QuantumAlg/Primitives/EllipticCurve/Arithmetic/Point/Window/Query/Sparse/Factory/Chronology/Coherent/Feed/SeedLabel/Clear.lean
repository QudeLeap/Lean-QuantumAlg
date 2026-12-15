/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.SeedLabel.Blank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.SeedLabel.PhysicalComplement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.SeedLabel.Transport
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Clear

/-! # The actual inverse clears the selected digit and leaves the next canonical affine label -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit EncodedBit.WindowLookup
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def ClearedSelectedColumn {Basis Ref : Type}
    (fed : Basis) (seeded blank : Frame.Controls × Address → Basis)
    (clear : Basis × Ref → Basis × Ref) (last : Basis) (reference : Ref) : Prop :=
  ∃ fields : Frame.Controls × Address, fed = seeded fields ∧ fields.1.2.1 = false ∧
    clear (blank fields, reference) = (last, reference)

private def closed_selected_column {Basis Ref : Type}
    (fed : Basis) (seeded blank : Frame.Controls × Address → Basis)
    (clear : Basis × Ref → Basis × Ref) (last : Basis) (reference : Ref)
    (fields : Frame.Controls × Address) (ready : fed = seeded fields)
    (normal : fields.1.2.1 = false) (done : clear (blank fields, reference) =
      (last, reference)) : PLift (ClearedSelectedColumn fed seeded blank clear last reference) :=
  PLift.up ⟨fields, ready, normal, done⟩

private lemma complete_placed_word {Data : Type} {labels : BinaryLabelEncoding Data}
    {ctx : RuntimeCtx .quantum} {total active : Nat}
    (layout : QubitLayout labels.width)
    (same : layout.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word labels active) (distinct : Function.Injective fun i => (target.bit i).wire)
    (ports : Ports ctx total active)
    (placements : ∀ bit, ports.wires bit =
      positionsOfEqualWires layout.toQuantum ctx.quantumLayout same (target.bit bit).wire)
    (seed : Data) (fed : ctx.register.Index)
    (complement :
      let embed := basisOfEqualWires layout.toQuantum ctx.quantumLayout same
      let basis := embed (layout.basisEquiv.symm (labels.encode seed))
      (bankCoordinates ports.wires ports.qubits basis).2 =
        (bankCoordinates ports.wires ports.qubits fed).2) :
    let embed := basisOfEqualWires layout.toQuantum ctx.quantumLayout same
    let encode (row : Data) := embed (layout.basisEquiv.symm (labels.encode row))
    ∃ digit, encode (resultSetConstant target digit seed) = fed := by
  let embed := basisOfEqualWires layout.toQuantum ctx.quantumLayout same
  let encoded (row : Data) := layout.basisEquiv.symm (labels.encode row)
  let outside := layout.toQuantum.restrictComplementBasis
    (Finset.univ.map (wordPosition target distinct))
  have carried := placed_word_complement_to_original layout same target distinct
    ports placements (embed (encoded seed)) fed complement
  have basis := congrArg outside (embed.symm_apply_apply (encoded seed))
  obtain ⟨digit, written⟩ := complete_word_basis layout target distinct seed (embed.symm fed)
    (basis.symm.trans carried)
  exact ⟨digit, (congrArg embed written).trans (embed.apply_symm_apply fed)⟩

private def blank_word_clears_placed {Data : Type} {labels : BinaryLabelEncoding Data}
    {ctx : RuntimeCtx .quantum} {total active : Nat}
    (layout : QubitLayout labels.width)
    (same : layout.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word labels active) (distinct : Function.Injective fun i => (target.bit i).wire)
    (ports : Ports ctx total active)
    (placements : ∀ bit, ports.wires bit =
      positionsOfEqualWires layout.toQuantum ctx.quantumLayout same (target.bit bit).wire)
    (blank next : Data) (digit : Fin (2 ^ active))
    (updated : resultSetConstant target digit blank = next)
    (Reference : Register) (reference : Reference.Index)
    (zero :
      let embed := basisOfEqualWires layout.toQuantum ctx.quantumLayout same
      let basis := embed (layout.basisEquiv.symm (labels.encode blank))
      (bankCoordinates ports.wires ports.qubits basis).1 = Partner.zeroBits active) :=
  let embed := basisOfEqualWires layout.toQuantum ctx.quantumLayout same
  let encoded (row : Data) := layout.basisEquiv.symm (labels.encode row)
  let outside := layout.toQuantum.restrictComplementBasis
    (Finset.univ.map (wordPosition target distinct))
  let untouched := resultSetConstant_complement layout target distinct digit blank
  let matching := (congrArg (outside ∘ encoded) updated).symm.trans untouched
  let retained := original_word_complement_to_placed layout same target distinct
    ports placements (encoded next) (encoded blank) matching
  PLift.up (clear_measured_digit_eq ports Reference (embed (encoded next), reference)
    (embed (encoded blank)) zero retained.symm)

private structure SelectedWordCoordinates {Raw Basis Fields Digit : Type}
    (set : Digit → Raw → Raw) (blank : Raw)
    (seeded : Fields → Basis) (preserved : Fields → Raw)
    (normalField : Fields → Prop) (fed : Basis) where
  fields : Fields
  digit : Digit
  original : fed = seeded fields
  normal : normalField fields
  successor : set digit blank = preserved fields

private def choose_set_fields {Data Basis Fields Digit : Type}
    (set : Digit → Data → Data) (place : Data → Basis)
    (seed blank : Data) (fed : Basis)
    (seeded successor : Fields → Data) (normalField : Fields → Prop)
    (represented : ∃ digit, place (set digit seed) = fed)
    (common : ∀ digit, ∃ fields, set digit seed = seeded fields ∧
      set digit blank = successor fields ∧ normalField fields) :
    SelectedWordCoordinates set blank (place ∘ seeded) successor normalField fed :=
  Classical.choice (by
    obtain ⟨digit, placed⟩ := represented
    obtain ⟨fields, source, target, normal⟩ := common digit
    exact ⟨{
      fields := fields
      digit := digit
      original := placed.symm.trans (congrArg place source)
      normal := normal
      successor := target
    }⟩)

private def sparse_seeded_fields {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (input numerator : Fin (2 ^ capacity)) (fields : Frame.Controls × Address) : Raw capacity :=
  Seed.seeded physical input numerator fields.1 (fields.2, 0)

private def sparse_blank_fields {capacity : Nat} (input numerator : Fin (2 ^ capacity))
    (fields : Frame.Controls × Address) : Raw capacity :=
  Seed.blank input numerator fields.1 (fields.2, 0)

private def clearedWordFields : Frame.Controls × Address := ((false, (false, false)), 0)

private def SamePlacedSeedComplement {params : Arithmetic.Sparse.Parameters}
    {capacity total active : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (ports : Ports ctx total active)
    (input numerator : Fin (2 ^ capacity)) (fed : ctx.register.Index) : Prop :=
  let seed := sparse_seeded_fields physical input numerator clearedWordFields
  (bankCoordinates ports.wires ports.qubits (Seed.basis physical seed)).2 =
    (bankCoordinates ports.wires ports.qubits fed).2

private def sparse_selected_pair_word {params : Arithmetic.Sparse.Parameters}
    {capacity width : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (stream : Fin 2) (bound : width ≤ 15)
    (input numerator nextInput nextNumerator : Fin (2 ^ capacity)) :=
  let flags : Frame.Controls := (false, (false, false))
  let seed := sparse_seeded_fields physical input numerator clearedWordFields
  let blank := sparse_blank_fields (capacity := capacity)
    nextInput nextNumerator clearedWordFields
  let controls : seed.1.2 = blank.1.2 := Inversion.Normal.Readout.seeded_flags
    (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin input numerator flags
  let selected (bit : Fin (width + 1)) := digit_get_of_same_flags_address capacity stream
    width bound bit seed blank controls rfl
  fun digit => digit_set_seed_and_blank
    (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin stream width bound
    input numerator nextInput nextNumerator flags 0 0 digit selected

private def reconstruct_selected_word {params : Arithmetic.Sparse.Parameters}
    {capacity totalBits width : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (bound : width ≤ 15) (ports : Ports ctx totalBits (width + 1))
    (placements : ∀ bit, ports.wires bit =
      physical.windowPlacement.position ((digitBit capacity stream width bound bit).wire))
    (input numerator nextInput nextNumerator : Fin (2 ^ capacity))
    (fed : ctx.register.Index)
    (same : SamePlacedSeedComplement physical ports input numerator fed) :=
  let seed := sparse_seeded_fields physical input numerator clearedWordFields
  let blank := sparse_blank_fields (capacity := capacity)
    nextInput nextNumerator clearedWordFields
  let layout := QubitLayout.canonical (encoding capacity).width
  let embed := basisOfEqualWires layout.toQuantum ctx.quantumLayout physical.sameWires
  let target := (Enable.layout capacity stream width bound).source
  let distinct := (Enable.layout capacity stream width bound).source_injective
  let placed (raw : Raw capacity) := embed (layout.basisEquiv.symm ((encoding capacity).encode raw))
  let represented := complete_placed_word layout physical.sameWires target distinct
    ports placements seed fed same
  let both := sparse_selected_pair_word physical stream bound input numerator
    nextInput nextNumerator
  choose_set_fields (resultSetConstant target) placed seed blank fed
    (sparse_seeded_fields physical input numerator)
    (sparse_blank_fields (capacity := capacity) nextInput nextNumerator)
    (fun fields => fields.1.2.1 = false)
    represented (fun digit => (both digit).down)

private def clear_selected_successor {params : Arithmetic.Sparse.Parameters}
    {capacity totalBits width : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (bound : width ≤ 15) (ports : Ports ctx totalBits (width + 1))
    (placements : ∀ bit, ports.wires bit =
      physical.windowPlacement.position ((digitBit capacity stream width bound bit).wire))
    (input numerator nextInput nextNumerator : Fin (2 ^ capacity))
    (fed : ctx.register.Index) (Reference : Register) (reference : Reference.Index)
    (same : SamePlacedSeedComplement physical ports input numerator fed) :=
  let selection := reconstruct_selected_word physical stream bound ports placements input
    numerator nextInput nextNumerator fed same
  let fields := selection.fields
  let blank := clearedPointLabel (capacity := capacity) nextInput nextNumerator
  let next := sparse_blank_fields (capacity := capacity) nextInput nextNumerator fields
  let layout := QubitLayout.canonical (encoding capacity).width
  let target := (Enable.layout capacity stream width bound).source
  let distinct := (Enable.layout capacity stream width bound).source_injective
  let zero := cleared_point_bank_zero physical stream bound ports placements
    nextInput nextNumerator
  let returned := (blank_word_clears_placed layout physical.sameWires target distinct
    ports placements blank next selection.digit selection.successor Reference reference zero).down
  closed_selected_column fed (placed_seeded_flags_address physical input numerator)
    (placed_blank_flags_address physical nextInput nextNumerator)
    (clearMeasuredDigit ports Reference) (Seed.basis physical blank) reference fields
    selection.original selection.normal returned

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
