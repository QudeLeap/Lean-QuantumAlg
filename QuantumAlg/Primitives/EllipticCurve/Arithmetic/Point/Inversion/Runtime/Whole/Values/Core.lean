/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Source.Values
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Values

/-!
# Real prepared constant reads through the actual main, Fold, length and core

The values below come from the four paid preparation operations and the
Stores actually returned by each preceding stage. The native core leaves
classical Store unchanged. No quantum initialization condition, inverse
certificate or supplied mathematical constant is used.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole

noncomputable section

open Execution EncodedBit GateSpec ClassicalRoutines.CounterDispatch
open MAU.Inversion.SharedEEA

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : Nat.le width (Nat.succ w))
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (Nat.succ w)) (scratch : CWriteRef ctx .bit)

/-- The true pure core preserves every original structural classical read in both directions. -/
lemma whole_core_record_read (backwards : Bool) (store : Store ctx)
    {shape : CShape} (observed : CInputRef ctx shape) :
    (coreRecord (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires backwards store).1.read observed = store.read observed := rfl

attribute [local irreducible] FoldCode.forwardRecord sourceStore

private lemma post_main_values
    (lengthBody : List (StoredNative.Chunk (MAU.Inversion.SharedEEA.encoding width) (Nat.succ w)))
    (separate : Constants.Separate refs) (store : Store ctx)
    (expectedPlus expectedHalf : Nat)
    (plusRead : (store.read (readWord refs.plus)).toNat = expectedPlus)
    (halfRead : (store.read (readWord refs.half)).toNat = expectedHalf)
    (plusPositive : 0 < expectedPlus) (halfPositive : 0 < expectedHalf)
    (scratchPlus : scratch.key ≠ refs.plus.key) (scratchHalf : scratch.key ≠ refs.half.key) :
    let folded := (FoldCode.forwardRecord (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch store).1
    let length := sourceStore (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch false
      lengthBody folded
    let core := (coreRecord (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires false length).1
    (core.read (readWord refs.plus)).toNat = expectedPlus ∧
      (core.read (readWord refs.half)).toNat = expectedHalf := by
  have plusStoredPositive : 0 < (store.read (readWord refs.plus)).toNat :=
    Nat.lt_of_lt_of_eq plusPositive plusRead.symm
  have halfStoredPositive : 0 < (store.read (readWord refs.half)).toNat :=
    Nat.lt_of_lt_of_eq halfPositive halfRead.symm
  intro folded length core
  have plus := FoldCode.fold_forward_plus_value (services := services)
    role within sameWires scratch refs separate store plusStoredPositive scratchPlus
  have half := FoldCode.fold_forward_half_value (services := services)
    role within sameWires scratch refs separate store halfStoredPositive scratchHalf
  exact ⟨(sourceStore_slot_value (services := services) role within sameWires refs scratch
    false lengthBody folded refs.plus scratchPlus).trans (plus.trans plusRead),
    (sourceStore_slot_value (services := services) role within sameWires refs scratch
      false lengthBody folded refs.half scratchHalf).trans (half.trans halfRead)⟩

/-- Both reads at the actual pre-Fold Store come from the original paid preparation. -/
lemma whole_prepared_main_values (separate : Constants.Separate refs) (store : Store ctx)
    (scratchPlus : scratch.key ≠ refs.plus.key) (scratchHalf : scratch.key ≠ refs.half.key) :
    let prepared := (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    let main := sourceStore (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch false
      (Runtime.sourceLoadChunks within) prepared
    (main.read (readWord refs.plus)).toNat = (store.read refs.input).toNat + 1 ∧
      (main.read (readWord refs.half)).toNat = (store.read refs.input).toNat / 2 + 1 := by
  let prepared : Store ctx :=
    (Constants.prepareStep (model := StoredBits.model services) refs store false).1
  have values := Constants.prepare_values (model := StoredBits.model services)
    refs separate store false
  exact ⟨(sourceStore_slot_value (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch false
      (Runtime.sourceLoadChunks within) prepared refs.plus scratchPlus).trans values.1,
    (sourceStore_slot_value (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch false
      (Runtime.sourceLoadChunks within) prepared refs.half scratchHalf).trans values.2⟩

/-- Paid preparation gives the actual plus and half reads at the real post-core Store. -/
lemma whole_prepared_core_values (separate : Constants.Separate refs) (store : Store ctx)
    (scratchPlus : scratch.key ≠ refs.plus.key) (scratchHalf : scratch.key ≠ refs.half.key) :
    let prepared := (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    let main := sourceStore (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch false
      (Runtime.sourceLoadChunks within) prepared
    let folded := (FoldCode.forwardRecord (w := w) (width := width) (ctx := ctx)
      (services := services)
      role within sameWires refs scratch main).1
    let length := sourceStore (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch false
      (initialLengthBody width (Nat.succ w)) folded
    let core := (coreRecord (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires false length).1
    (core.read (readWord refs.plus)).toNat = (store.read refs.input).toNat + 1 ∧
      (core.read (readWord refs.half)).toNat = (store.read refs.input).toNat / 2 + 1 := by
  have values := whole_prepared_main_values (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch separate store scratchPlus scratchHalf
  intro prepared main folded length core
  exact post_main_values (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires refs scratch (initialLengthBody width (Nat.succ w)) separate main
    ((store.read refs.input).toNat + 1) ((store.read refs.input).toNat / 2 + 1)
    values.1 values.2 (Nat.zero_lt_succ ((store.read refs.input).toNat))
    (Nat.zero_lt_succ ((store.read refs.input).toNat / 2)) scratchPlus scratchHalf

end

end Inversion.Runtime.Whole

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
