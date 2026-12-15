/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Fed.Label
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Point.ColumnAt
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.Address.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.Address.Selected
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.CutLabel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Row
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Digit

/-! # The actual selected feed supplies the original query digit without re-encoding a row -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling EncodedBit
open QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Source
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma selected_affine_has_raw {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (first last : Fin (2 ^ capacity)) (fed : ctx.register.Index)
    (normal : SelectedAffineFields physical first last fed) :
    ∃ raw : Raw capacity, fed = Seed.basis physical raw := by
  obtain ⟨flags, address, same, _⟩ := normal
  exact ⟨Seed.seeded physical first last flags (address, 0), same⟩

private lemma seeded_affine_selected_digit {params : Arithmetic.Sparse.Parameters}
    {capacity total : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (index : WindowIndex total)
    (ports : Ports ctx total (selectedDigitWidth index capacity))
    (placements : ∀ bit, ports.wires bit = physical.windowPlacement.position
      ((digitBit capacity index.stream (rowAddressWidth index capacity)
        (index.queryAddressBound capacity) bit).wire))
    (branch : ((Qubits total).prod (Qubits total)).Index)
    (fed : ctx.register.Index)
    (raw : ∃ value : Raw capacity, fed = Seed.basis physical value)
    (observed : binaryEquiv (selectedDigitWidth index capacity)
      (bankCoordinates ports.wires ports.qubits fed).1 =
        originalWindowQueryDigit branch index capacity) :
    chronologicalRawDigit index (physicalRaw physical fed) =
      originalWindowQueryDigit branch index capacity := by
  obtain ⟨value, label⟩ := raw
  subst fed
  exact (original_selected_digit_domain physical index ports placements branch value observed).down

private lemma actual_feed_selected_label {ctx : RuntimeCtx .quantum}
    {total before active later : Nat} {S : Register}
    (ports : Ports ctx total active)
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index)
    (Reference : Register) (basis : (ctx.register.prod (S.prod Reference)).Index)
    (original : S.Index) (inputCut : CutLabel coordinates before original basis.2.1) :
    let partition := coordinates.trans (segmentPartition before active later)
    let fed := selectedFeedBasis ports partition Reference basis
    binaryEquiv active (bankCoordinates ports.wires ports.qubits fed.1).1 =
      (partition original).1 := by
  intro partition fed
  have placed := congrArg Prod.fst
    (selected_feed_bank_coordinates ports partition Reference basis)
  exact (congrArg (binaryEquiv active) placed).trans
    (((binaryEquiv active).apply_symm_apply (partition basis.2.1).1).trans
      (cut_label_selected_original coordinates original basis.2.1 inputCut))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
