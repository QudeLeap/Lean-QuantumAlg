/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Stages

/-!
# Store projections and read preservation for either actual source direction

These interfaces project the Store returned by the existing source record.
Both directions and arbitrary stored chunk bodies share the same preservation
proof. No additional circuit, record, or classical execution is constructed.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole

noncomputable section

open Execution EncodedBit GateSpec ClassicalRoutines.CounterDispatch
open MAU.Inversion.SharedEEA

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

private def initialLengthBody (width capacity : Nat) :
    List (StoredNative.Chunk (MAU.Inversion.SharedEEA.encoding width) capacity) :=
  [⟨none, InitialLengthWrite.gates width⟩]

private def sourceStore (backwards : Bool)
    (body : List (StoredNative.Chunk (MAU.Inversion.SharedEEA.encoding width) (w + 1)))
    (store : Store ctx) : Store ctx :=
  (sourceRecord (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires refs scratch backwards body store).1

private lemma sourceStore_read (backwards : Bool)
    (body : List (StoredNative.Chunk (MAU.Inversion.SharedEEA.encoding width) (w + 1)))
    (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (separate : scratch.key ∉ observed.storageKeys) :
    (sourceStore (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch backwards
      body store).read observed = store.read observed :=
  StoredNative.record_other (allowAllocation := false) (services := services)
    (QubitLayout.canonical _) sameWires (Runtime.modulusInputs refs.input) scratch
    (directed role within backwards body) store observed separate

private lemma sourceStore_slot_value (backwards : Bool)
    (body : List (StoredNative.Chunk (MAU.Inversion.SharedEEA.encoding width) (w + 1)))
    (store : Store ctx) (slot : CWriteRef ctx (.unsignedWord ((w + 1) + 3)))
    (different : scratch.key ≠ slot.key) :
    ((sourceStore (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch backwards
      body store).read (readWord slot)).toNat = (store.read (readWord slot)).toNat :=
  congrArg (fun value : CShape.Value (.unsignedWord ((w + 1) + 3)) => value.toNat)
    (sourceStore_read (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch backwards
      body store (readWord slot)
      (by simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using different))

end

end Inversion.Runtime.Whole

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
