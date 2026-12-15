/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Source.Values
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Output.Values

/-!
# Complete original input reads at the two final source boundaries

The forward terminal unload and the fresh reverse main load receive their
actual preceding Stores. Existing full Fold and output frame equations
preserve every separated structural reference through those prefixes.
Paid preparation then supplies the original input read without a numeric
replacement or a whole-Store equality assumption.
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

private lemma forward_unload_prefix_frame
    (mainBody lengthBody :
      List (StoredNative.Chunk (MAU.Inversion.SharedEEA.encoding width) (w + 1)))
    (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (halfSeparate : refs.half.key ∉ observed.storageKeys)
    (plusSeparate : refs.plus.key ∉ observed.storageKeys)
    (scratchSeparate : scratch.key ∉ observed.storageKeys) :
    let main := sourceStore (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch false mainBody store
    let folded := (FoldCode.forwardRecord (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch main).1
    let length := sourceStore (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch false lengthBody folded
    let core := (coreRecord (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires false length).1
    let output := (OutputCode.forwardRecord (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch core).1
    output.read observed = store.read observed := by
  let main : Store ctx := sourceStore (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch false mainBody store
  let folded : Store ctx := (FoldCode.forwardRecord (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch main).1
  let length : Store ctx := sourceStore (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch false lengthBody folded
  have mainRead := sourceStore_read (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch false mainBody store
    observed scratchSeparate
  have foldRead := FoldCode.forwardRecord_frame (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch main observed
    halfSeparate plusSeparate scratchSeparate
  have lengthRead := sourceStore_read (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch false lengthBody folded
    observed scratchSeparate
  have outputRead := OutputCode.output_correctionRecord_frame (w := w) (width := width)
    (ctx := ctx) (services := services) role within sameWires refs scratch false length observed
    plusSeparate scratchSeparate
  exact outputRead.trans (lengthRead.trans (foldRead.trans mainRead))

private lemma backward_main_prefix_frame
    (unloadBody lengthBody :
      List (StoredNative.Chunk (MAU.Inversion.SharedEEA.encoding width) (w + 1)))
    (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (halfSeparate : refs.half.key ∉ observed.storageKeys)
    (plusSeparate : refs.plus.key ∉ observed.storageKeys)
    (scratchSeparate : scratch.key ∉ observed.storageKeys) :
    let unload := sourceStore (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch true unloadBody store
    let output := (OutputCode.backwardRecord (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch unload).1
    let core := (coreRecord (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires true output).1
    let length := sourceStore (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch true lengthBody core
    let folded := (FoldCode.backwardRecord (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch length).1
    folded.read observed = store.read observed := by
  let unload : Store ctx := sourceStore (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch true unloadBody store
  let output : Store ctx := (OutputCode.backwardRecord (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch unload).1
  let length : Store ctx := sourceStore (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch true lengthBody output
  have unloadRead := sourceStore_read (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch true unloadBody store
    observed scratchSeparate
  have outputRead := OutputCode.output_correctionRecord_frame (w := w) (width := width)
    (ctx := ctx) (services := services) role within sameWires refs scratch true unload observed
    plusSeparate scratchSeparate
  have lengthRead := sourceStore_read (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch true lengthBody output
    observed scratchSeparate
  have foldRead := FoldCode.backwardRecord_frame (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch length observed
    halfSeparate plusSeparate scratchSeparate
  exact foldRead.trans (lengthRead.trans (outputRead.trans unloadRead))

/-- The actual forward terminal unload reads the original full input value. -/
lemma whole_prepared_forward_unload_input (separate : Constants.Separate refs) (store : Store ctx)
    (scratchSeparate : scratch.key ∉ refs.input.storageKeys) :
    let prepared := (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    let main := sourceStore (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch false (Runtime.sourceLoadChunks within) prepared
    let folded := (FoldCode.forwardRecord (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch main).1
    let length := sourceStore (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch false [⟨none, InitialLengthWrite.gates width⟩] folded
    let core := (coreRecord (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires false length).1
    let output := (OutputCode.forwardRecord (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch core).1
    output.read refs.input = store.read refs.input := by
  have prepared := Constants.prepare_input (model := StoredBits.model services)
    refs separate store false
  have prefixRead := forward_unload_prefix_frame (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch (Runtime.sourceLoadChunks within)
    [⟨none, InitialLengthWrite.gates width⟩]
    (Constants.prepareStep (model := StoredBits.model services) refs store false).1 refs.input
    separate.input_avoids_half separate.input_avoids_plus scratchSeparate
  exact prefixRead.trans prepared

/-- Fresh reverse main loading receives the original full input after its actual prefix. -/
lemma whole_prepared_backward_main_input (separate : Constants.Separate refs) (store : Store ctx)
    (scratchSeparate : scratch.key ∉ refs.input.storageKeys) :
    let prepared := (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    let unload := sourceStore (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch true (UnloadSource.outputChunks within) prepared
    let output := (OutputCode.backwardRecord (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch unload).1
    let core := (coreRecord (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires true output).1
    let length := sourceStore (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch true [⟨none, InitialLengthWrite.gates width⟩] core
    let folded := (FoldCode.backwardRecord (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch length).1
    folded.read refs.input = store.read refs.input := by
  have prepared := Constants.prepare_input (model := StoredBits.model services)
    refs separate store false
  have prefixRead := backward_main_prefix_frame (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch (UnloadSource.outputChunks within)
    [⟨none, InitialLengthWrite.gates width⟩]
    (Constants.prepareStep (model := StoredBits.model services) refs store false).1 refs.input
    separate.input_avoids_half separate.input_avoids_plus scratchSeparate
  exact prefixRead.trans prepared

end

end Inversion.Runtime.Whole

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
