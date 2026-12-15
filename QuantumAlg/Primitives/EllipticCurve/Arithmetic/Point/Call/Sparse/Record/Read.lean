/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Blocks

/-!
# Original structural reads after the complete sparse arithmetic call

The real reset and both paid mask schedules retain each protected input.
The proof uses the actual prefix and fresh reverse records, including their
complete paths. It makes no replacement of the returned Store by the input.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Parameters

noncomputable section

open Execution

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx) {services : ClassicalOracleModel}

/-- The actual complete measured record preserves a protected original read. -/
lemma completeRecord_read {shape : CShape} (observed : CInputRef ctx shape)
    (outputsFree : ∀ index, (physical.results.output index).key ∉ observed.storageKeys)
    (maskFree : physical.results.mask.key ∉ observed.storageKeys)
    (scratchFree : physical.scratch.key ∉ observed.storageKeys)
    (kind : Call.Kind) {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (outcome : Call.ResetOutcome (services := services) physical.frame) :
    (Call.Record.stageCompleteRecord physical.frame
      (Blocks.head physical kind) (Blocks.last physical kind)
      (physical.beforeRecord kind) (physical.tailRecord kind) original outcome).1.read observed =
        original.1.read observed := by
  exact Call.Record.complete_record_read physical.frame physical.children
    physical.stream physical.width physical.widthBound
    (physical.controlledRecord physical.normalProgram .temporary)
    (physical.controlledRecord physical.forwardProgram .normal)
    (physical.controlledRecord physical.backwardProgram)
    (fun selected => physical.nativeRecord (physical.saveProgram selected))
    physical.phaseRecord physical.swapRecord observed outputsFree maskFree
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun selected store => physical.phaseRecord_read selected store observed scratchFree)
    (fun _ => rfl) kind original outcome


private lemma fixedVector_key_ne {length : Nat} {element other : CShape}
    (column : CWriteRef ctx (.fixedVector length element)) (target : CWriteRef ctx other)
    (different : other ≠ .fixedVector length element) : target.key ≠ column.key := by
  intro same
  exact different (CStorageRef.storageRef_shape_eq_of_key
    target.toCStorageRef column.toCStorageRef same)

/-- Typed table arrays cannot alias this call's finite outcome bits, packed mask or scratch. -/
lemma completeRecord_fixedVector_read {length : Nat} {element : CShape}
    (column : CWriteRef ctx (.fixedVector length element))
    (kind : Call.Kind) {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (outcome : Call.ResetOutcome (services := services) physical.frame) :
    (Call.Record.stageCompleteRecord physical.frame
      (Blocks.head physical kind) (Blocks.last physical kind)
      (physical.beforeRecord kind) (physical.tailRecord kind) original outcome).1.read
        (.storage column.toCStorageRef) = original.1.read (.storage column.toCStorageRef) := by
  exact physical.completeRecord_read (.storage column.toCStorageRef)
    (fun index => by
      change (physical.results.output index).key ∉ [column.key]
      simpa only [List.mem_singleton] using fixedVector_key_ne column
        (physical.results.output index) (by intro same; cases same))
    (by
      change physical.results.mask.key ∉ [column.key]
      simpa only [List.mem_singleton] using fixedVector_key_ne column
        physical.results.mask (by intro same; cases same))
    (by
      change physical.scratch.key ∉ [column.key]
      simpa only [List.mem_singleton] using fixedVector_key_ne column
        physical.scratch (by intro same; cases same))
    kind original outcome

end
end Parameters
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
