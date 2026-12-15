/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.PreservedDivision
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Retained.OperandRead
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Initial.Prepared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paired.At
import QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Index

/-! # All later original arithmetic operands survive each complete measured window record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence ClassicalAlgorithms.Modular Window.Source
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] SmallOrder.Preparation.windowBaseCount divisionInputShape

private lemma stored_read_congruence {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {shape : CShape} {left right : CInputRef ctx shape} (references : left = right)
    {first last : Store ctx} (same : last.read left = first.read left) :
    last.read right = first.read right :=
  (congrArg (fun read : CInputRef ctx shape => last.read read = first.read read) references).mp same

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (position : ChronologicalPosition scalarWidth)
  (row : ChronologicalPosition scalarWidth)

private def following_division_selection :=
  let bank := leftBank base capacity scalarWidth empty params within odd nontrivial position
  let future := originalWindowTableRow (@sparseIndex scalarWidth row)
  let offset := originalStoredOffset base capacity scalarWidth empty
  let avoids := original_factory_work_avoids_offset base capacity scalarWidth
    (SmallOrder.Preparation.windowBaseCount scalarWidth) empty
  WindowDivisionSelection.mk (bank := bank) offset future avoids

private lemma retained_stable_read_matches_following_row :
    let bank := leftBank base capacity scalarWidth empty params within odd nontrivial position
    let selection := following_division_selection base capacity scalarWidth empty params within
      odd nontrivial position row
    selected_bank_division_ref (total := scalarWidth + 4) bank selection =
      chronologicalDivisionRead base capacity scalarWidth empty params within odd nontrivial row
        := @chronological_division_read_lifted base capacity scalarWidth empty params within odd
          nontrivial row

private def retained_following_row_record_reads
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
    (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
      services Reference state position) :=
  let index := @sparseIndex scalarWidth position
  let bank := leftBank base capacity scalarWidth empty params within odd nontrivial position
  let fit := chronological_window_within index capacity
  let coordinates := chronologicalCutCoordinates capacity position
  let selection := following_division_selection base capacity scalarWidth empty params within
    odd nontrivial position row
  let preserve := actual_window_keeps_original_division_inputs bank fit coordinates services
    environment spec Reference state clear selection
  PLift.up preserve


end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
