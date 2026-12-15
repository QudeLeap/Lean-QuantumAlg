/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Source.Values
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Output.Values

/-!
# Actual constant reads at the fresh backward Fold boundary

The paid preparation is followed by the real backward unload, output, core
and length records. The final Store is the input to backward Fold, including
every preceding scratch write and restored constant. The original input read
and both prepared numeric values are retained without quantum-state premises.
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

private lemma backward_output_reads (separate : Constants.Separate refs)
    (store output : Store ctx)
    (actual : (OutputCode.backwardRecord (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch store).1 = output)
    (positive : 0 < (store.read (readWord refs.plus)).toNat)
    (scratchInput : scratch.key ∉ refs.input.storageKeys)
    (scratchPlus : scratch.key ≠ refs.plus.key) (scratchHalf : scratch.key ≠ refs.half.key) :
    (output.read (readWord refs.plus)).toNat = (store.read (readWord refs.plus)).toNat ∧
      (output.read (readWord refs.half)).toNat = (store.read (readWord refs.half)).toNat ∧
        output.read refs.input = store.read refs.input := by
  dsimp only [OutputCode.backwardRecord] at actual
  have plus := OutputCode.output_correctionRecord_plus_value (w := w) (width := width)
    (ctx := ctx) (services := services) role within sameWires refs scratch true store
      positive scratchPlus
  have half := OutputCode.output_correctionRecord_half_value (w := w) (width := width)
    (ctx := ctx) (services := services) role within sameWires refs scratch true store
      separate scratchHalf
  have input := OutputCode.output_correctionRecord_input (w := w) (width := width)
    (ctx := ctx) (services := services) role within sameWires refs scratch true store
      separate scratchInput
  have actualPlus := congrArg
    (fun value : Store ctx => (value.read (readWord refs.plus)).toNat) actual
  have actualHalf := congrArg
    (fun value : Store ctx => (value.read (readWord refs.half)).toNat) actual
  have actualInput := congrArg (fun value : Store ctx => value.read refs.input) actual
  exact ⟨actualPlus.symm.trans plus, actualHalf.symm.trans half, actualInput.symm.trans input⟩

attribute [local irreducible] sourceStore OutputCode.backwardRecord

private lemma backward_post_unload_values
    (lengthBody :
      List (StoredNative.Chunk (MAU.Inversion.SharedEEA.encoding width) (w + 1)))
    (separate : Constants.Separate refs) (store : Store ctx)
    (expectedPlus expectedHalf : Nat) (expectedInput : CShape.Value (.unsignedWord (w + 1)))
    (plusRead : (store.read (readWord refs.plus)).toNat = expectedPlus)
    (halfRead : (store.read (readWord refs.half)).toNat = expectedHalf)
    (inputRead : store.read refs.input = expectedInput) (plusPositive : 0 < expectedPlus)
    (scratchInput : scratch.key ∉ refs.input.storageKeys)
    (scratchPlus : scratch.key ≠ refs.plus.key) (scratchHalf : scratch.key ≠ refs.half.key) :
    let output := (OutputCode.backwardRecord (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch store).1
    let core := (coreRecord (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires true output).1
    let length := sourceStore (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch true lengthBody core
    (length.read (readWord refs.plus)).toNat = expectedPlus ∧
      (length.read (readWord refs.half)).toNat = expectedHalf ∧
        length.read refs.input = expectedInput := by
  intro output core length
  have reads := backward_output_reads (services := services)
    role within sameWires refs scratch separate store output rfl
    (Nat.lt_of_lt_of_eq plusPositive plusRead.symm) scratchInput scratchPlus scratchHalf
  exact ⟨(sourceStore_slot_value (services := services)
    role within sameWires refs scratch true lengthBody core refs.plus scratchPlus).trans
      (reads.1.trans plusRead),
    (sourceStore_slot_value (services := services)
      role within sameWires refs scratch true lengthBody core refs.half scratchHalf).trans
      (reads.2.1.trans halfRead),
    (sourceStore_read (services := services)
      role within sameWires refs scratch true lengthBody core refs.input scratchInput).trans
      (reads.2.2.trans inputRead)⟩

private lemma backward_prefix_values
    (unloadBody lengthBody :
      List (StoredNative.Chunk (MAU.Inversion.SharedEEA.encoding width) (w + 1)))
    (separate : Constants.Separate refs) (store : Store ctx)
    (expectedPlus expectedHalf : Nat) (expectedInput : CShape.Value (.unsignedWord (w + 1)))
    (plusRead : (store.read (readWord refs.plus)).toNat = expectedPlus)
    (halfRead : (store.read (readWord refs.half)).toNat = expectedHalf)
    (inputRead : store.read refs.input = expectedInput) (plusPositive : 0 < expectedPlus)
    (scratchInput : scratch.key ∉ refs.input.storageKeys)
    (scratchPlus : scratch.key ≠ refs.plus.key) (scratchHalf : scratch.key ≠ refs.half.key) :
    let unload := sourceStore (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch true unloadBody store
    let output := (OutputCode.backwardRecord (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch unload).1
    let core := (coreRecord (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires true output).1
    let length := sourceStore (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch true lengthBody core
    (length.read (readWord refs.plus)).toNat = expectedPlus ∧
      (length.read (readWord refs.half)).toNat = expectedHalf ∧
        length.read refs.input = expectedInput := by
  dsimp only
  generalize unloadDefinition : sourceStore (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch true unloadBody store = unload
  have plusValue := sourceStore_slot_value (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch true unloadBody store
      refs.plus scratchPlus
  have halfValue := sourceStore_slot_value (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch true unloadBody store
      refs.half scratchHalf
  have inputValue := sourceStore_read (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch true unloadBody store
      refs.input scratchInput
  have unloadPlus : (unload.read (readWord refs.plus)).toNat = expectedPlus :=
    (congrArg (fun value : Store ctx => (value.read (readWord refs.plus)).toNat)
      unloadDefinition).symm.trans (plusValue.trans plusRead)
  have unloadHalf : (unload.read (readWord refs.half)).toNat = expectedHalf :=
    (congrArg (fun value : Store ctx => (value.read (readWord refs.half)).toNat)
      unloadDefinition).symm.trans (halfValue.trans halfRead)
  have unloadInput : unload.read refs.input = expectedInput :=
    (congrArg (fun value : Store ctx => value.read refs.input)
      unloadDefinition).symm.trans (inputValue.trans inputRead)
  exact backward_post_unload_values (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch lengthBody separate unload
    expectedPlus expectedHalf expectedInput unloadPlus unloadHalf unloadInput plusPositive
    scratchInput scratchPlus scratchHalf

private lemma prepared_backward_prefix_values
    (unloadBody lengthBody :
      List (StoredNative.Chunk (MAU.Inversion.SharedEEA.encoding width) (w + 1)))
    (separate : Constants.Separate refs) (store : Store ctx)
    (scratchInput : scratch.key ∉ refs.input.storageKeys)
    (scratchPlus : scratch.key ≠ refs.plus.key) (scratchHalf : scratch.key ≠ refs.half.key) :
    let prepared := (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    let unload := sourceStore (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch true unloadBody prepared
    let output := (OutputCode.backwardRecord (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch unload).1
    let core := (coreRecord (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires true output).1
    let length := sourceStore (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch true lengthBody core
    (length.read (readWord refs.plus)).toNat = (store.read refs.input).toNat + 1 ∧
      (length.read (readWord refs.half)).toNat = (store.read refs.input).toNat / 2 + 1 ∧
        length.read refs.input = store.read refs.input := by
  have positive : 0 < (store.read refs.input).toNat + 1 :=
    Nat.zero_lt_succ ((store.read refs.input).toNat)
  have values := Constants.prepare_values (model := StoredBits.model services)
    refs separate store false
  have input := Constants.prepare_input (model := StoredBits.model services)
    refs separate store false
  exact backward_prefix_values (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch unloadBody lengthBody separate
    (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    ((store.read refs.input).toNat + 1) ((store.read refs.input).toNat / 2 + 1)
    (store.read refs.input) values.1 values.2 input positive scratchInput scratchPlus scratchHalf

/-- Backward Fold receives the actual values retained through unload, output, core and length. -/
lemma whole_prepared_backward_fold_values (separate : Constants.Separate refs) (store : Store ctx)
    (scratchInput : scratch.key ∉ refs.input.storageKeys)
    (scratchPlus : scratch.key ≠ refs.plus.key) (scratchHalf : scratch.key ≠ refs.half.key) :
    let prepared := (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    let unload := sourceStore (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch true (UnloadSource.outputChunks within) prepared
    let output := (OutputCode.backwardRecord (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch unload).1
    let core := (coreRecord (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires true output).1
    let length := sourceStore (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch true (initialLengthBody width (Nat.succ w)) core
    (length.read (readWord refs.plus)).toNat = (store.read refs.input).toNat + 1 ∧
      (length.read (readWord refs.half)).toNat = (store.read refs.input).toNat / 2 + 1 ∧
        length.read refs.input = store.read refs.input := by
  exact prepared_backward_prefix_values (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch (UnloadSource.outputChunks within)
    (initialLengthBody width (Nat.succ w)) separate store
    scratchInput scratchPlus scratchHalf

end

end Inversion.Runtime.Whole

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
