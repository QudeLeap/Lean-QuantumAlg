/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Readout
import all QuantumAlg.Core.Execution.Borrowed.Classical
import all QuantumAlg.Core.Execution.Store

/-!
# Both actual input words inside the same borrowed observation

The complete borrowed observation retains the actual modulus and base in
their original order, through owned quantum preparation and every retained
measurement cell. The read equalities hold for arbitrary existing stores.
-/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint

open Execution

noncomputable section

private abbrev resultFrame (t width : Nat) : RuntimeCtx .quantum :=
  Sampling.Native.Framed.resultContext (pre width) (pre_quantumWires width) t width

private def resultInput {shape : CShape} (t width : Nat)
    (input : CInputRef (pre width) shape) : CInputRef (resultFrame t width) shape :=
  CInputRef.underRetained
    (input.underOwnedLayout (pre width).canonicalFreshKey (Sampling.Native.runtimeLayout t width)
      (pre width).canonicalFreshKey_fresh
      (Sampling.Native.Framed.preparationDisjoint (pre width) (pre_quantumWires width) t width))
    (prepared t width).canonicalFreshKey (.bits t) (prepared t width).canonicalFreshKey_fresh

private lemma measuredBorrowedShape (t width count : Nat) :
    (MeasurementCells.context (resultFrame t width) 2 count).borrowedClassicalShape =
      .product (.unsignedWord (width + 1)) (.product (.canonicalResidue width) .unit) := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih

private lemma read_underRetained {ctx : RuntimeCtx .quantum} {shape observed : CShape}
    (key : StorageKey) (fresh : key ∉ ctx.keys)
    (store : Store (ctx.addRetained key shape fresh)) (input : CInputRef ctx observed) :
    store.read (input.underRetained key shape fresh) =
      (⟨store.cells.2⟩ : Store ctx).read input := by
  induction input with
  | storage => rfl
  | product first second firstIH secondIH =>
      exact congrArg₂ CShape.Value.product firstIH secondIH
  | fixedVector entries entriesIH =>
      exact congrArg CShape.Value.fixedVector (funext entriesIH)
  | first source sourceIH => exact congrArg CShape.Value.first sourceIH
  | second source sourceIH => exact congrArg CShape.Value.second sourceIH
  | vectorGet source index sourceIH => exact congrArg (fun value => value.get index) sourceIH
  | bitsGet source index sourceIH => exact congrArg (fun value => value.bitGet index) sourceIH
  | wordBitGet source index sourceIH =>
      exact congrArg (fun value => value.wordBitGet index) sourceIH

private lemma measuredBorrowedRead (t width count : Nat)
    (store : Store (MeasurementCells.context (resultFrame t width) 2 count)) :
    Equiv.cast (congrArg CShape.Value (measuredBorrowedShape t width count))
        store.readBorrowedClassical =
      .product
        (store.read (MeasurementCells.liftInput 2
          (resultInput t width (modulusSourceRef width)) count))
        (.product (store.read (MeasurementCells.liftInput 2
          (resultInput t width (baseSourceRef width)) count)) .unit) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp only [MeasurementCells.liftInput, read_underRetained]
      let earlier : Store (MeasurementCells.context (resultFrame t width) 2 count) :=
        ⟨store.cells.2⟩
      exact ih earlier

/-- The initial joint observation contains both actual source words. -/
lemma input_borrowedRead (width : Nat) (store : Store (pre width)) :
    store.readBorrowedClassical =
      .product (store.read (modulusSourceRef width))
        (.product (store.read (baseSourceRef width)) .unit) := rfl

/-- The full sampler transports exactly that same two-word borrowed observation. -/
lemma sampling_borrowedRead (t width : Nat) (store : Store (samplingPost t width)) :
    (samplingCode t width).borrowedClassicalValueTransport store.readBorrowedClassical =
      .product (store.read (samplingInput t width (modulusSourceRef width)))
        (.product (store.read (samplingInput t width (baseSourceRef width))) .unit) :=
  measuredBorrowedRead t width t store

/-- Equality of the whole borrowed interface forces both actual source reads to agree. -/
lemma source_reads_of_borrowed_eq (t width : Nat)
    (final : Store (samplingPost t width)) (initial : Store (pre width))
    (same : (samplingCode t width).borrowedClassicalValueTransport final.readBorrowedClassical =
      initial.readBorrowedClassical) :
    final.read (samplingInput t width (modulusSourceRef width)) =
        initial.read (modulusSourceRef width) ∧
      final.read (samplingInput t width (baseSourceRef width)) =
        initial.read (baseSourceRef width) := by
  rw [sampling_borrowedRead, input_borrowedRead] at same
  exact ⟨congrArg CShape.Value.first same,
    congrArg (fun value => value.second.first) same⟩

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint
