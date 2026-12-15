/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Sampler.Native.Semantics
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Sampler.Native.Values
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Store
import all QuantumAlg.Core.Execution.Store.Ext

/-!
# Each actual sample writes the original caller's offset word

All work-word reads below follow the real prefix, sample write, decoder and
native arithmetic. Actual allocation supplies distinct work keys and separation
from transported caller references. The restricted output is a sole write for
every source bit string, even on invalid stored-order blocks.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetSampler.Native

open Execution ClassicalWorkspace

noncomputable section

section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- Proof-side encoding of the integer already named by the actual sampled bit string. -/
def decodedWord (sample : CShape.Value (.bits width)) : CShape.Word width :=
  .unsignedWord (BitWord.Random.sampleEquiv width sample)

private lemma word_eq_of_toNat_eq {bits : Nat} (first second : CShape.Word bits)
    (same : first.toNat = second.toNat) : first = second := by
  cases first with
  | unsignedWord first =>
      cases second with
      | unsignedWord second =>
          exact congrArg CShape.Value.unsignedWord (Fin.ext same)

private lemma cells_key_ne (cells : Cells ctx (shapes width)) (distinct : cells.Distinct)
    (first second : Fin 4) (different : first ≠ second) :
    (cellAt cells first).ref.key ≠ (cellAt cells second).ref.key := by
  intro same
  exact different (ClassicalWorkspace.workspaceCells_cellAt_key_injective cells distinct same)

/-- The stores written by the real private stages, before the one caller output write. -/
def preparedStore (cells : Cells ctx (shapes width)) (store : Store ctx)
    (order : CShape.Word (width + 1)) (sample : CShape.Value (.bits width)) : Store ctx :=
  let divisor := Resource.WordUnaryOpcode.eval .decrement (width + 1)
    (Resource.WordUnaryOpcode.eval .copy (width + 1) order)
  let decoded := decodedWord sample
  let widened := CShape.wordResize (width + 1) decoded
  let reduced := Resource.WordBinaryOpcode.eval .remainder (width + 1)
    (.product widened divisor)
  let incremented := Resource.WordUnaryOpcode.eval .increment (width + 1) reduced
  (((((store.write (divisorCell cells) divisor).write (sampleCell cells) sample).write
    (decodedCell cells) decoded).write (workCell cells) widened).write
      (workCell cells) reduced).write (workCell cells) incremented

private lemma restrict_cell_write {outer : RuntimeCtx kind} (cells : Cells ctx (shapes width))
    (transport : Transport outer ctx) (separated : cells.TransportSeparated transport)
    (index : Fin 4) (store : Store ctx) (value : ((shapes width).get index).Value) :
    transport.restrict (store.write (cellAt cells index).ref value) = transport.restrict store := by
  apply (transport.workspaceTransport_readsAs_restrict_iff).mp
  intro shape input
  exact (Store.read_write_of_not_mem_storageKeys store (cellAt cells index).ref value
    (transport.liftInput input)
    (Cells.workspaceCells_cellAt_transport_avoids cells transport separated input index)).trans
      (transport.workspaceTransport_restrict_readsAs store input)

/-- Every actual private write preserves the restricted original caller store. -/
lemma preparedStore_restrict {outer : RuntimeCtx kind} (cells : Cells ctx (shapes width))
    (transport : Transport outer ctx) (separated : cells.TransportSeparated transport)
    (store : Store ctx) (order : CShape.Word (width + 1))
    (sample : CShape.Value (.bits width)) :
    transport.restrict (preparedStore cells store order sample) = transport.restrict store := by
  have sampleFrame (current : Store ctx) (value : CShape.Value (.bits width)) :
      transport.restrict (current.write (sampleCell cells) value) = transport.restrict current :=
    restrict_cell_write cells transport separated 0 current value
  have decodedFrame (current : Store ctx) (value : CShape.Word width) :
      transport.restrict (current.write (decodedCell cells) value) = transport.restrict current :=
    restrict_cell_write cells transport separated 1 current value
  have workFrame (current : Store ctx) (value : CShape.Word (width + 1)) :
      transport.restrict (current.write (workCell cells) value) = transport.restrict current :=
    restrict_cell_write cells transport separated 2 current value
  have divisorFrame (current : Store ctx) (value : CShape.Word (width + 1)) :
      transport.restrict (current.write (divisorCell cells) value) = transport.restrict current :=
    restrict_cell_write cells transport separated 3 current value
  dsimp only [preparedStore]
  rw [workFrame, workFrame, workFrame, decodedFrame, sampleFrame, divisorFrame]

end

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

private lemma prefixStep_store (order : CInputRef ctx (.unsignedWord (width + 1)))
    (cells : Cells ctx (shapes width)) (store : Store ctx) :
    (prefixStep (model := model) order cells store).1 = store.write (divisorCell cells)
      (Resource.WordUnaryOpcode.eval .decrement (width + 1)
        (Resource.WordUnaryOpcode.eval .copy (width + 1) (store.read order))) := by
  apply Store.store_eq_write_of_read_frame
  · change ((store.applyOp (copyOrderOp order cells)).applyOp (decrementOp cells)).read
      (.storage (decrementOp cells).outputRef.toCStorageRef) = _
    rw [Store.read_applyOp_output]
    change Resource.WordUnaryOpcode.eval .decrement (width + 1)
      ((store.applyOp (copyOrderOp order cells)).read
        (.storage (copyOrderOp order cells).outputRef.toCStorageRef)) = _
    rw [Store.read_applyOp_output]
    rfl
  · intro shape other different
    change ((store.applyOp (copyOrderOp order cells)).applyOp (decrementOp cells)).read
      (.storage other) = _
    exact (Store.read_applyOp_of_not_mem_storageKeys _ (decrementOp cells) (.storage other)
      (by simpa only [decrementOp, ClassicalOp.outputRef, CInputRef.storageKeys,
        List.mem_singleton] using different)).trans
        (Store.read_applyOp_of_not_mem_storageKeys store (copyOrderOp order cells) (.storage other)
          (by simpa only [copyOrderOp, ClassicalOp.outputRef, CInputRef.storageKeys,
            List.mem_singleton] using different))

private lemma decoder_store (cells : Cells ctx (shapes width)) (distinct : cells.Distinct)
    (store : Store ctx) (sample : CShape.Value (.bits width))
    (sampled : store.read (readCell (sampleCell cells)) = sample) :
    (TerminalDecode.foldStep (model := model) (decodedCell cells)
      (List.ofFn (fun index => CInputRef.bitsGet (readCell (sampleCell cells)) index)) store).1 =
        store.write (decodedCell cells) (decodedWord sample) := by
  have separate : (decodedCell cells).key ≠ (sampleCell cells).key :=
    cells_key_ne cells distinct 1 0 (by decide)
  apply Store.store_eq_write_of_read_frame
  · apply word_eq_of_toNat_eq
    have readOutput := TerminalDecode.terminalDecode_intoFromBitRefs_read_output
      (model := model) .bigEndian
      (fun index => CInputRef.bitsGet (readCell (sampleCell cells)) index)
      (decodedCell cells) store (by
        intro index
        simpa only [CInputRef.storageKeys, readCell, List.mem_singleton] using separate)
    have decodedValue :
        (ClassicalAlgorithms.TerminalDecode.eval
          (TerminalDecode.decodeInputFromBitRefs .bigEndian store
            (fun index => CInputRef.bitsGet (readCell (sampleCell cells)) index))).val =
              (BitWord.Random.sampleEquiv width sample).val := by
      cases sample with
      | bits values =>
          change (ClassicalAlgorithms.TerminalDecode.eval
            ⟨.bigEndian, fun index =>
              ((store.read (readCell (sampleCell cells))).bitGet index).toBool⟩).val = _
          rw [sampled]
          exact decoded_sample_index width (.bits values)
    exact readOutput.trans decodedValue
  · intro shape other different
    exact TerminalDecode.terminalDecode_fold_read_other (model := model)
      (decodedCell cells) _ store (.storage other)
      (by simpa only [CInputRef.storageKeys, List.mem_singleton] using different)

omit [BitWord.Selected model] in
private lemma read_product {left right : CShape} (store : Store ctx)
    (first : CInputRef ctx left) (second : CInputRef ctx right) :
    store.read (.product first second) = .product (store.read first) (store.read second) := rfl

/-- The exact body record follows all real private writes, then its single caller write. -/
lemma bodyStep_store (order : CInputRef ctx (.unsignedWord (width + 1)))
    (cells : Cells ctx (shapes width)) (distinct : cells.Distinct)
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx)
    (sample : CShape.Value (.bits width)) :
    (bodyStep (model := model) order cells output store sample).1 =
      (preparedStore cells store (store.read order) sample).write output
        (arithmeticValue width (store.read order) (decodedWord sample)) := by
  have sampleDivisor : (sampleCell cells).key ≠ (divisorCell cells).key :=
    cells_key_ne cells distinct 0 3 (by decide)
  have decodedDivisor : (decodedCell cells).key ≠ (divisorCell cells).key :=
    cells_key_ne cells distinct 1 3 (by decide)
  have workDivisor : (workCell cells).key ≠ (divisorCell cells).key :=
    cells_key_ne cells distinct 2 3 (by decide)
  have earlier := prefixStep_store (model := model) order cells store
  have decoded := decoder_store (model := model) cells distinct
    ((prefixStep (model := model) order cells store).1.write (sampleCell cells) sample)
    sample (Store.read_write_same _ _ _)
  dsimp only [bodyStep, suffixStep]
  rw [decoded, earlier]
  simp only [BitWord.instructionStep, Store.applyOp, widenOp, remainderOp, incrementOp,
    finishOp, ClassicalOp.inputRef, ClassicalOp.outputRef, ClassicalOp.eval,
    read_product (model := model),
    readCell, Store.read_write_same,
    Store.read_write_other _ (sampleCell cells) (divisorCell cells).toCStorageRef _ sampleDivisor,
    Store.read_write_other _ (decodedCell cells) (divisorCell cells).toCStorageRef _ decodedDivisor,
    Store.read_write_other _ (workCell cells) (divisorCell cells).toCStorageRef _ workDivisor]
  rfl

/-- Actual allocation separation leaves precisely the original caller output written per sample. -/
lemma bodyStep_restrict_store {outer : RuntimeCtx model.kind}
    (order : CInputRef outer (.unsignedWord (width + 1)))
    (cells : Cells ctx (shapes width)) (distinct : cells.Distinct)
    (transport : Transport outer ctx) (separated : cells.TransportSeparated transport)
    (output : CWriteRef outer (.unsignedWord width)) (store : Store ctx)
    (sample : CShape.Value (.bits width)) :
    transport.restrict (bodyStep (model := model) (transport.liftInput order) cells
      (transport.liftWrite output) store sample).1 =
        (transport.restrict store).write output
          (arithmeticValue width ((transport.restrict store).read order) (decodedWord sample)) := by
  rw [bodyStep_store (model := model) _ cells distinct,
    transport.workspaceTransport_restrict_write, preparedStore_restrict cells transport separated,
    transport.workspaceTransport_restrict_readsAs store order]

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetSampler.Native
