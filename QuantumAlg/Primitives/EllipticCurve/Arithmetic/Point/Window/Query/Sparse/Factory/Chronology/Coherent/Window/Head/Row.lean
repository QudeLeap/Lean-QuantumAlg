/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.FedFacts
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Paid.Row.Action
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Division.Separation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paired.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Initial.Prepared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Bank
import QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.SelectedStoreRead
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Head.Shape

/-! # The original paid row in the actual head record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular Window.Source
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def transport_protected_key {Key : Type} (key : Key)
    {first second : List Key} (same : first = second) (free : ¬ List.Mem key first) :
    PLift (¬ List.Mem key second) := by
  cases same
  exact PLift.up free

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private def chronological_affine_row_scratch_free
    (position : ChronologicalPosition scalarWidth) :=
  let total := Nat.add scalarWidth 4
  let left := leftBank base capacity scalarWidth empty params within odd nontrivial position
  let old := originalStoredOffset base capacity scalarWidth empty
  let free := retained_division_scratch_avoids_read left.frame old left.row total
  let same := chronological_division_read_lifted base capacity scalarWidth empty params within
    odd nontrivial position
  let outer := chronologicalRetainedContext base capacity scalarWidth empty
  let scratch : CWriteRef outer (.finite 2) :=
    chronologicalScratch base capacity scalarWidth empty
  let scratchKey := @CStorageRef.key .quantum outer (.finite 2)
    (@CWriteRef.toCStorageRef .quantum outer (.finite 2) scratch)
  let keys := @CInputRef.storageKeys .quantum outer (divisionInputShape capacity)
  let footprint := congrArg keys same
  let carry := @transport_protected_key StorageKey scratchKey
  carry footprint free

section Selection

variable (data : OriginalAffineColumnInputs params capacity scalarWidth)

private def original_affine_paid_row_selection :=
  let position := data.position
  let index := @sparseIndex scalarWidth position
  let bank := affine_head_bank_shape base capacity scalarWidth empty params within odd
    nontrivial position
  let scratch := chronologicalScratch base capacity scalarWidth empty
  let offset := retainedStoredOffset base capacity scalarWidth empty
  let stream := @chronologicalSecond scalarWidth position
  let row := @chronologicalTableIndex scalarWidth position
  let separate := chronological_affine_row_scratch_free base capacity scalarWidth empty params
    within odd nontrivial position
  let count := SmallOrder.Preparation.windowBaseCount scalarWidth
  let outer := chronologicalRetainedContext base capacity scalarWidth empty
  let select := @PaidHeadRowSelection.mk params capacity (Nat.mul 2 (Nat.succ count))
    (index.queryHighRemaining capacity) (index.queryLowWidth capacity) scalarWidth count
    outer bank scratch data.witness data.large stream row offset
  select separate.down

end Selection

variable (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
  {History : Type} [Fintype History]
  (state : RetainedPairedState base capacity scalarWidth empty services Reference History)

private def actual_affine_row_value_at_entry
    (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
      services Reference state data.position)
    (entry : PaidHeadInputRecord (chronologicalRetainedContext base capacity scalarWidth empty)
      services History) :=
  let position := data.position
  let bank := affine_head_bank_shape base capacity scalarWidth empty params within odd
    nontrivial position
  let ports := affine_head_ports_shape base capacity scalarWidth empty params within odd
    nontrivial position
  let scratch := currentScratch base capacity scalarWidth empty
  let part := affine_head_partition_shape capacity scalarWidth position
  let selected := original_affine_paid_row_selection base capacity scalarWidth empty params
    within odd nontrivial data
  let witness := @OriginalAffineColumnInputs.witness params capacity scalarWidth data
  let head := actual_head_paid_row_value bank
  let placed := head ports scratch part services environment witness selected Reference
  let supported := affine_head_zero_shape base capacity scalarWidth empty params within odd
    nontrivial position services Reference state clear
  let observed := placed state supported
  observed entry


private def actual_affine_division_operand
    (entry : AffinePointNativeRecord
      (outer := chronologicalRetainedContext base capacity scalarWidth empty) services History) :=
  let position := data.position
  let read := chronologicalDivisionRead base capacity scalarWidth empty params within odd
    nontrivial position
  let ctx := chronologicalRetainedContext base capacity scalarWidth empty
  @selected_store_read .quantum ctx (divisionInputShape capacity) read entry.1

private def checked_original_affine_input
    (entry : AffinePointNativeRecord
      (outer := chronologicalRetainedContext base capacity scalarWidth empty) services History) :=
  let position := data.position
  let operands := actual_affine_division_operand base capacity scalarWidth empty params within odd
    nontrivial services data entry
  let initial := @chronologicalDivisionDomain capacity scalarWidth position data.witness
  let agree := @chronological_division_domain_eq_selected_row capacity scalarWidth position
    data.witness
  fun (legal : initial operands) => PLift.up ((congrFun agree operands).mp legal)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
