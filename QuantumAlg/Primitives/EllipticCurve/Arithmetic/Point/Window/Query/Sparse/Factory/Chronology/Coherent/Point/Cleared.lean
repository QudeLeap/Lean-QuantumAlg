/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.SeedLabel.Blank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Successor

/-! # The original Point successor is the blank column cleared by the actual inverse -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve Window.Source
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma carried_controls_of_false_normal (flags : Frame.Controls)
    (normal : flags.2.1 = false) :
    Inputs.firstDivisionControls flags.1 flags.2.2 = flags := by
  rcases flags with ⟨first, middle, last⟩
  change middle = false at normal
  subst middle
  rfl

private lemma successor_blank_of_raw_fields {capacity : Nat}
    (raw : Raw capacity) (input numerator : Fin (2 ^ capacity))
    (fields : Frame.Controls × Address)
    (flags : raw.1.2 = fields.1) (address : raw.2.1 = fields.2)
    (normal : fields.1.2.1 = false) :
    Seed.blank input numerator (Inputs.firstDivisionControls raw.1.2.1 raw.1.2.2.2)
      (raw.2.1, 0) = Seed.blank input numerator fields.1 (fields.2, 0) := by
  have carried := congrArg (fun flags : Frame.Controls =>
    Inputs.firstDivisionControls flags.1 flags.2.2) flags
  exact congrArg₂ (Seed.blank input numerator)
    (carried.trans (carried_controls_of_false_normal fields.1 normal))
    (congrArg (fun value : Address => (value, (0 : Extra capacity))) address)

private def original_successor_blank_of_selected_seed
    {params : Arithmetic.Sparse.Parameters} {capacity scalarWidth : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (input numerator : Fin (2 ^ capacity)) (fed : ctx.register.Index)
    (fields : Frame.Controls × Address)
    (seeded : fed = placed_seeded_flags_address physical input numerator fields)
    (normal : fields.1.2.1 = false) :=
  let selected := Seed.seeded physical input numerator fields.1 (fields.2, 0)
  let raw := (congrArg (physicalRaw physical) seeded).trans
    (physicalRaw_basis physical selected)
  let flags := (congrArg (fun value : Raw capacity => value.1.2) raw).trans
    (Inversion.Normal.Readout.seeded_flags (Arithmetic.Sparse.modulus params) capacity
      physical.inversionWithin input numerator fields.1)
  let address : (physicalRaw physical fed).2.1 = fields.2 :=
    congrArg (fun value : Raw capacity => value.2.1) raw
  let next := sparsePrefixAffine witness offset branch (position.val + 1)
  let before := chronologicalPointSuccessorRaw physical witness offset branch position fed
  let moved := successor_blank_of_raw_fields (physicalRaw physical fed)
    (coordinateWord witness.curve next.x) (coordinateWord witness.curve next.y)
    fields flags address normal
  let applyBasis := Seed.basis physical
  PLift.up ((congrArg applyBasis (show before = _ from rfl)).trans (congrArg applyBasis moved))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
