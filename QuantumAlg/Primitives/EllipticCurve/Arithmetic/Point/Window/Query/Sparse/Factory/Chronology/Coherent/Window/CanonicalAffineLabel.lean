/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.BranchLabel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.SelectedReadout

/-! # The native affine basis labels agree with the original scheduled prefix labels -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

section Affine

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low scalarWidth : Nat} {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (data : OriginalAffineColumnInputs params capacity scalarWidth) (Reference : Register)
  (external : Reference.Index)

private lemma current_affine_basis_canonical :
    let Ref := PairedExecutionReference scalarWidth Reference
    let actual := original_affine_cut_reference data Reference external
    affine_input_basis bank Ref data actual =
      pointBranchLabel bank.same data.witness data.offset Reference data.position.val
        data.branch external := by
  dsimp only [affine_input_basis, current_original_words, bank_source_basis, pointBranchLabel,
    affinePrefixRaw, original_affine_cut_reference, original_chronological_cut_data,
    original_affine_branch, affine_point_coordinate_words]

private lemma next_affine_basis_canonical :
    let total := Nat.add scalarWidth 4
    let Ref := PairedExecutionReference scalarWidth Reference
    let words := next_original_affine_words data.witness data.offset data.branch data.position
    let before := sourceCutAt total (Nat.succ data.position.val) (original_affine_branch data)
    bank_source_basis bank Ref (clearedPointLabel words.1 words.2) (before, external) =
      pointBranchLabel bank.same data.witness data.offset Reference (Nat.succ data.position.val)
        data.branch external := by
  dsimp only [bank_source_basis, pointBranchLabel, affinePrefixRaw, next_original_affine_words,
    original_affine_branch]

end Affine

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
