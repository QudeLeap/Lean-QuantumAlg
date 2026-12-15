/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Model.BitWord.Random
import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Components.Classical.TerminalDecode.Circuit
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate

/-!
# Paid native sampling of a nonzero stored-order offset

The order is read from an existing widened word and copied into private work.
One actual random-bit leaf produces the source bits. The existing big-endian
decoder materializes their integer through shifts and stored-bit increments.
Native resizing, remainder and increment then write the final narrow offset.
Every constructor uses only public widths and actual storage references.

The code is total on every stored order, including zero and one. Mathematical
nonzero-range guarantees require the original stored order to be between two
and the narrow word capacity; these guards are not executable parameters.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetSampler.Native

open Execution ClassicalWorkspace

noncomputable section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- Four actual private cells retain the source bits, decoded value, work and divisor. -/
def shapes (width : Nat) : List CShape :=
  [.bits width, .unsignedWord width, .unsignedWord (width + 1), .unsignedWord (width + 1)]

/-- The original uniform bit-string output is a real private writable cell. -/
def sampleCell (cells : Cells ctx (shapes width)) : CWriteRef ctx (.bits width) :=
  (cellAt cells ⟨0, by change 0 < 4; decide⟩).ref

/-- Decoding materializes the source integer in a distinct narrow word. -/
def decodedCell (cells : Cells ctx (shapes width)) : CWriteRef ctx (.unsignedWord width) :=
  (cellAt cells ⟨1, by change 1 < 4; decide⟩).ref

/-- Remainder and increment reuse this genuinely owned widened work word. -/
def workCell (cells : Cells ctx (shapes width)) : CWriteRef ctx (.unsignedWord (width + 1)) :=
  (cellAt cells ⟨2, by change 2 < 4; decide⟩).ref

/-- Copying the borrowed order before decrement leaves its original value live. -/
def divisorCell (cells : Cells ctx (shapes width)) : CWriteRef ctx (.unsignedWord (width + 1)) :=
  (cellAt cells ⟨3, by change 3 < 4; decide⟩).ref

/-- Structural read of an actual owned destination. -/
def readCell {shape : CShape} (cell : CWriteRef ctx shape) : CInputRef ctx shape :=
  .storage cell.toCStorageRef

/-- The original order is copied by one charged existing native instruction. -/
def copyOrderOp (order : CInputRef ctx (.unsignedWord (width + 1)))
    (cells : Cells ctx (shapes width)) :
    ClassicalOp (.unsignedWord (width + 1)) (.unsignedWord (width + 1)) ctx ctx :=
  .wordUnary .copy (width + 1) ctx order (divisorCell cells)

/-- The actual private copy becomes the remainder divisor through wrapping decrement. -/
def decrementOp (cells : Cells ctx (shapes width)) :
    ClassicalOp (.unsignedWord (width + 1)) (.unsignedWord (width + 1)) ctx ctx :=
  .wordUnary .decrement (width + 1) ctx (readCell (divisorCell cells)) (divisorCell cells)

/-- The decoded random word is widened by one actual native resize. -/
def widenOp (cells : Cells ctx (shapes width)) :
    ClassicalOp (.unsignedWord width) (.unsignedWord (width + 1)) ctx ctx :=
  .wordResize width (width + 1) ctx (readCell (decodedCell cells)) (workCell cells)

/-- Both operands are read before the in-place work-word remainder is written. -/
def remainderOp (cells : Cells ctx (shapes width)) :
    ClassicalOp (.product (.unsignedWord (width + 1)) (.unsignedWord (width + 1)))
      (.unsignedWord (width + 1)) ctx ctx :=
  .wordBinary .remainder (width + 1) ctx
    (.product (readCell (workCell cells)) (readCell (divisorCell cells))) (workCell cells)

/-- The real remainder is shifted into the nonzero interval by a charged increment. -/
def incrementOp (cells : Cells ctx (shapes width)) :
    ClassicalOp (.unsignedWord (width + 1)) (.unsignedWord (width + 1)) ctx ctx :=
  .wordUnary .increment (width + 1) ctx (readCell (workCell cells)) (workCell cells)

/-- Only this final actual resize writes the caller's narrow output. -/
def finishOp (cells : Cells ctx (shapes width)) (output : CWriteRef ctx (.unsignedWord width)) :
    ClassicalOp (.unsignedWord (width + 1)) (.unsignedWord width) ctx ctx :=
  .wordResize (width + 1) width ctx (readCell (workCell cells)) output

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

/-- Snapshot the real order before drawing or decoding the uniform source bits. -/
def orderPrefix (order : CInputRef ctx (.unsignedWord (width + 1)))
    (cells : Cells ctx (shapes width)) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (copyOrderOp order cells))
    (BitWord.instruction (execution := model) (decrementOp cells))

/-- The actual big-endian decoder and all four remaining native word operations. -/
def suffix (cells : Cells ctx (shapes width)) (output : CWriteRef ctx (.unsignedWord width)) :
    Circuit model ctx ctx :=
  .seq (TerminalDecode.into (model := model) .bigEndian
      (readCell (sampleCell cells)) (decodedCell cells))
    (.seq (BitWord.instruction (execution := model) (widenOp cells))
      (.seq (BitWord.instruction (execution := model) (remainderOp cells))
        (.seq (BitWord.instruction (execution := model) (incrementOp cells))
          (BitWord.instruction (execution := model) (finishOp cells output)))))

/-- No source integer or stored order value is used to construct this fixed syntax. -/
def body (order : CInputRef ctx (.unsignedWord (width + 1)))
    (cells : Cells ctx (shapes width)) (output : CWriteRef ctx (.unsignedWord width)) :
    Circuit model ctx ctx :=
  .seq (orderPrefix (model := model) order cells)
    (.seq (BitWord.Random.code (execution := model) (sampleCell cells))
      (suffix (model := model) cells output))

/-- Allocate and release all four private work cells around the same actual body. -/
def into (order : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) : Circuit model ctx ctx :=
  withCells ctx (shapes width) fun cells _ transport _ =>
    body (model := model) (transport.liftInput order) cells (transport.liftWrite output)

/-- A genuinely fresh retained output keeps every older caller reference outside all writes. -/
abbrev ResultCtx (ctx : RuntimeCtx kind) (width : Nat)
    (key : StorageKey) (fresh : key ∉ ctx.keys) : RuntimeCtx kind :=
  ctx.addRetained key (.unsignedWord width) fresh

/-- Read the actual retained output, without a proof-side value decoder in the operand. -/
def resultRef (ctx : RuntimeCtx kind) (width : Nat) (key : StorageKey)
    (fresh : key ∉ ctx.keys) : CInputRef (ResultCtx ctx width key fresh) (.unsignedWord width) :=
  .storage (CStorageRef.retainedHead ctx key (.unsignedWord width) fresh)

/-- The retained sampler reads the original order through its actual allocation transport. -/
def retained (order : CInputRef ctx (.unsignedWord (width + 1)))
    (key : StorageKey) (fresh : key ∉ ctx.keys) :
    Circuit model ctx (ResultCtx ctx width key fresh) :=
  .seq (.retain ctx key (.unsignedWord width) fresh)
    (into (model := model) (order.underRetained key (.unsignedWord width) fresh)
      (CWriteRef.retainedHead ctx key (.unsignedWord width) fresh))

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetSampler.Native
