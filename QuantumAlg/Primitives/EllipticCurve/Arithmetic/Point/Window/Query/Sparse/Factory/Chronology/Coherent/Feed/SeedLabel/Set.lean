/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Hadamard

/-! # The original selected word keeps the seeded coordinates and normal flag -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit EncodedBit.WindowLookup

noncomputable section

private lemma seeded_basis_of_digit_set
    {params : Arithmetic.Sparse.Parameters} {capacity width : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (stream : Fin 2) (bounded : width ≤ 15)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (address : Address) (suffix : Extra capacity) (column : ctx.register.Index)
    (digit : Fin (2 ^ (width + 1)))
    (rebuilt : Seed.basis physical
      (resultSetConstant (Enable.layout capacity stream width bounded).source digit
        (Seed.seeded physical input numerator flags (address, suffix))) = column) :
    ∃ nextFlags : Frame.Controls, ∃ nextAddress : Address,
      column = Seed.basis physical
        (Seed.seeded physical input numerator nextFlags (nextAddress, suffix)) ∧
      nextFlags.2.1 = flags.2.1 := by
  obtain ⟨nextFlags, nextAddress, exactSeed, normal⟩ := digit_set_seed
    (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin stream width bounded
    input numerator flags address suffix digit
  exact ⟨nextFlags, nextAddress, rebuilt.symm.trans
    (congrArg (Seed.basis physical) exactSeed), normal⟩

private lemma sparse_seeded_label_of_original_complement
    {params : Arithmetic.Sparse.Parameters} {capacity width : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (stream : Fin 2) (bounded : width ≤ 15)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (address : Address) (suffix : Extra capacity) (column : ctx.register.Index)
    (complement :
      let layout := QubitLayout.canonical (encoding capacity).width
      let target := (Enable.layout capacity stream width bounded).source
      let distinct := (Enable.layout capacity stream width bounded).source_injective
      let selected := Finset.univ.map (wordPosition target distinct)
      layout.toQuantum.restrictComplementBasis selected
          (layout.basisEquiv.symm
            ((encoding capacity).encode (Seed.seeded physical input numerator flags
              (address, suffix)))) =
        layout.toQuantum.restrictComplementBasis selected
          ((basisOfEqualWires layout.toQuantum ctx.quantumLayout physical.sameWires).symm
            column)) :
    ∃ nextFlags : Frame.Controls, ∃ nextAddress : Address,
      column = Seed.basis physical
        (Seed.seeded physical input numerator nextFlags (nextAddress, suffix)) ∧
      nextFlags.2.1 = flags.2.1 := by
  let layout := QubitLayout.canonical (encoding capacity).width
  let embedding := basisOfEqualWires layout.toQuantum ctx.quantumLayout physical.sameWires
  let target := (Enable.layout capacity stream width bounded).source
  let distinct := (Enable.layout capacity stream width bounded).source_injective
  let seeded := Seed.seeded physical input numerator flags (address, suffix)
  obtain ⟨digit, rebuilt⟩ := complete_word_basis layout target distinct seeded
    (embedding.symm column) complement
  have placed : Seed.basis physical (resultSetConstant target digit seeded) = column :=
    (congrArg embedding rebuilt).trans (embedding.apply_symm_apply column)
  exact seeded_basis_of_digit_set physical stream bounded input numerator flags address suffix
    column digit placed

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
