/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Key.IndexEquality
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Key.Separation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.ReadProtection
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Domain
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code

/-! # The actual offset reload and reset keep the carried paid rows. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

open Execution ClassicalWorkspace Sampling Window.Source Query.Sparse.Source
open Query.Sparse.Source.PreparedReset
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = [])

private lemma write_key_aligned_with_original_read
    {ctx : RuntimeCtx .quantum} {shape : CShape} (output : CWriteRef ctx shape)
    {actual : StorageKey} (read : CInputRef ctx shape) (same : actual = output.key)
    (source : read = .storage output.toCStorageRef) : actual ∈ read.storageKeys := by
  subst actual
  rw [source]
  exact List.mem_singleton_self _

private lemma retry_reload_key_in_prepared_offset :
    (retryRawWrite base capacity scalarWidth empty).key ∈
      (Factory.Prepared.offsetRead base capacity scalarWidth
        (SmallOrder.Preparation.windowBaseCount scalarWidth) empty).storageKeys :=
  let prepared := retryPreparedOffset base capacity scalarWidth empty
  let count := retryPositionsCount scalarWidth
  let retained := MeasurementCells.liftWrite 2 prepared count
  let lift := retryTransport base capacity scalarWidth empty
  let old := Factory.Prepared.offsetRead base capacity scalarWidth
    (SmallOrder.Preparation.windowBaseCount scalarWidth) empty
  let carried := (Transport.liftWrite_key lift retained).trans
    (MeasurementCells.liftWrite_key 2 prepared count)
  @write_key_aligned_with_original_read
    (chronologicalPreparedContext base capacity scalarWidth empty) _ prepared
    (retryRawWrite base capacity scalarWidth empty).key old carried
    (retryPreparedOffset_read base capacity scalarWidth empty)

end

section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private lemma admitted_key_excludes_paid_keys {Key : Type} {key : Key}
    {paid input : List Key} (separate : List.Mem key paid → Not (List.Mem key input))
    (admitted : List.Mem key input) : Not (List.Mem key paid) :=
  fun used => separate used admitted

private lemma paid_row_excludes_admitted_offset_key
    {ctx : RuntimeCtx .quantum} {width rows : Nat}
    (frame : Outer.Frame ctx width rows) (row : Fin rows)
    (offset : CInputRef ctx (PointEquality.RawPointShape width))
    (separate : List.Disjoint (List.ofFn frame.keyAt) offset.storageKeys)
    (key : StorageKey) (admitted : List.Mem key offset.storageKeys) :
    Not (List.Mem key (divisionOperands frame row).storageKeys) :=
  admitted_key_excludes_paid_keys
    (paid_row_avoids_of_frame_avoids frame row offset separate key) admitted

private def ReloadReadExcludesKey {ctx : RuntimeCtx .quantum} {shape : CShape}
    (read : CInputRef ctx shape) (key : StorageKey) : Prop :=
  Not (List.Mem key read.storageKeys)

private lemma reload_read_excludes_key_of_keys
    {ctx : RuntimeCtx .quantum} {shape : CShape} (read : CInputRef ctx shape)
    {key : StorageKey} {prepared : List StorageKey}
    (same : read.storageKeys = prepared) (free : Not (List.Mem key prepared)) :
    ReloadReadExcludesKey read key :=
  aligned_keys_not_mem (actual := key) (expected := key) rfl same free

private lemma retry_reload_avoids_paid_operand (position : ChronologicalPosition scalarWidth) :
    ReloadReadExcludesKey
      (actualRetryPaidOperandRead base capacity scalarWidth empty params within odd
        nontrivial position)
      (retryRawWrite base capacity scalarWidth empty).key :=
  let index := Sampling.chronologicalIndex (scalarWidth + 4) position
  let count := SmallOrder.Preparation.windowBaseCount scalarWidth
  let frame := Factory.Prepared.tableFrame base capacity scalarWidth count empty
  let row := originalWindowTableRow index
  let offset := Factory.Prepared.offsetRead base capacity scalarWidth count empty
  let raw := retryRawWrite base capacity scalarWidth empty
  let separate := original_factory_frame_avoids_offset base capacity scalarWidth count empty
  let actual := actualRetryPaidOperandRead base capacity scalarWidth empty params within odd
    nontrivial position
  let keys := retry_operand_keys_eq_prepared base capacity scalarWidth empty params within odd
    nontrivial position
  let admitted := retry_reload_key_in_prepared_offset base capacity scalarWidth empty
  let free := paid_row_excludes_admitted_offset_key frame row offset separate raw.key admitted
  reload_read_excludes_key_of_keys actual keys free

private def ReloadRowKeysSeparated {ctx : RuntimeCtx .quantum} {shape : CShape}
    (read : CInputRef ctx shape) (loaded reset : StorageKey) : Prop :=
  let keys := read.storageKeys
  loaded ∉ keys ∧ reset ∉ keys

private lemma reload_row_keys_along_read_eq {ctx : RuntimeCtx .quantum} {shape : CShape}
    {before after : CInputRef ctx shape} {loaded reset : StorageKey}
    (same : before = after) (keptLoaded : loaded ∉ before.storageKeys)
    (keptReset : reset ∉ before.storageKeys) : ReloadRowKeysSeparated after loaded reset := by
  cases same
  exact ⟨keptLoaded, keptReset⟩

private def RetryLoadRowKeyProtection : Prop :=
  ∀ index : WindowIndex (scalarWidth + 4),
    let read := retryPaidTableOperand base capacity scalarWidth empty params within
      odd nontrivial index
    ReloadRowKeysSeparated read (retryRawWrite base capacity scalarWidth empty).key
      (retryResetResult base capacity scalarWidth empty).key

private lemma retry_reload_protects_original_paid_rows :
    RetryLoadRowKeyProtection base capacity scalarWidth empty params within odd nontrivial := by
  intro index
  let position := positionForWindowIndex index
  let same := retry_operand_at_chronological_index base capacity scalarWidth empty params within
    odd nontrivial index
  let offset := retry_reload_avoids_paid_operand base capacity scalarWidth empty params within
    odd nontrivial position
  let reset := retry_operands_reset_free base capacity scalarWidth empty params within
    odd nontrivial position
  exact reload_row_keys_along_read_eq same offset reset

end

end
end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
