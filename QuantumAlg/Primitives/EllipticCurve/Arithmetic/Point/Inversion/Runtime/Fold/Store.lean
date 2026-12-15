/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Values

/-!
# Shared Store projections of actual paid Fold records

Both directions use these projections and read-preservation equations. They
refer to the existing real records, without constructing a second program
or assuming constant labels from a caller.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldCode

noncomputable section

open Execution EncodedBit GateSpec ClassicalRoutines.CounterDispatch

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (scratch : CWriteRef ctx .bit)

private def nativeStore (backwards : Bool)
    (source : CInputRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) : Store ctx :=
  (nativeRecord (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires scratch backwards source body store).1

private def negativeStore (backwards : Bool)
    (slot : CWriteRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) : Store ctx :=
  (negativeRecord (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires scratch backwards slot body store).1

private lemma nativeStore_slot_value (backwards : Bool)
    (source : CInputRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) (observed : CWriteRef ctx (.unsignedWord ((w + 1) + 3)))
    (different : scratch.key ≠ observed.key) :
    ((nativeStore (services := services) role within sameWires scratch backwards
      source body store).read (readWord observed)).toNat =
        (store.read (readWord observed)).toNat :=
  native_slot_value (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires scratch backwards source body store observed different

private lemma negativeStore_other_slot_value (backwards : Bool)
    (slot observed : CWriteRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) (slotDifferent : slot.key ≠ observed.key)
    (scratchDifferent : scratch.key ≠ observed.key) :
    ((negativeStore (services := services) role within sameWires scratch backwards
      slot body store).read (readWord observed)).toNat =
        (store.read (readWord observed)).toNat :=
  negative_other_slot_value (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires scratch backwards slot observed body store slotDifferent scratchDifferent

private lemma negativeStore_restores (backwards : Bool)
    (slot : CWriteRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) (positive : 0 < (store.read (readWord slot)).toNat)
    (different : scratch.key ≠ slot.key) :
    ((negativeStore (services := services) role within sameWires scratch backwards
      slot body store).read (readWord slot)).toNat =
        (store.read (readWord slot)).toNat :=
  negativeRecord_restores (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires scratch backwards slot body store positive different

end

end Inversion.Runtime.FoldCode

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
