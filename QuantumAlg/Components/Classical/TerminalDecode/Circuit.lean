/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Classical.TerminalDecode.Encoding
public import QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Components.Classical.TerminalDecode.Encoding
import all QuantumAlg.Core.Execution.Circuit

/-!
# Native terminal decoder instructions

Each source bit is read after an actual in-place left shift. A stored true bit
selects the increment instruction; a false bit selects identity. Both bit orders
use the same literal fold. No branch computes a decoded word or hides a lookup.

The fold contains exactly the target width's number of shifts. Consequently
its final word is independent of the initial accumulator, without a separate
clearing event. Retained execution allocates the result before this same fold.
-/

namespace QuantumAlg.ClassicalRoutines.TerminalDecode

open ClassicalAlgorithms.TerminalDecode

noncomputable section

/-- Native left shift of the existing accumulator cell. -/
def shiftOp {kind : ProblemKind} {ctx : RuntimeCtx kind}
    (width : Nat) (output : CWriteRef ctx (OutputShape width)) :
    ClassicalOp (OutputShape width) (OutputShape width) ctx ctx :=
  .wordUnary .shiftLeft width ctx (writeInput output) output

/-- Native increment of that same cell in the selected true branch. -/
def incrementOp {kind : ProblemKind} {ctx : RuntimeCtx kind}
    (width : Nat) (output : CWriteRef ctx (OutputShape width)) :
    ClassicalOp (OutputShape width) (OutputShape width) ctx ctx :=
  .wordUnary .increment width ctx (writeInput output) output

/-- Append one actual structural source bit through stored classical selection. -/
def bitRefRoutine {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}
    (input : CInputRef ctx .bit) (output : CWriteRef ctx (OutputShape width)) :
    Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (shiftOp width output))
    (.ifBit input
      (BitWord.instruction (execution := model) (incrementOp width output)) (.id ctx))

/-- The selected sum arm retains its complete child path and identifies the stored bit. -/
def bitRefSelected {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}
    (input : CInputRef ctx .bit) (output : CWriteRef ctx (OutputShape width))
    (path : (bitRefRoutine (model := model) input output).Path) : Bool :=
  match path.2 with
  | Sum.inl _ => true
  | Sum.inr _ => false

/-- Literal ordered composition of the source-addressed append instructions. -/
def foldBitRefs {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}
    (output : CWriteRef ctx (OutputShape width)) :
    List (CInputRef ctx .bit) → Circuit model ctx ctx
  | [] => .id ctx
  | input :: rest => .seq (bitRefRoutine (model := model) input output)
      (foldBitRefs (model := model) output rest)

/-- Decode a fixed vector of actual bit references into one existing writable word. -/
def intoFromBitRefs {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}
    (order : BitOrder) (inputs : Fin width → CInputRef ctx .bit)
    (output : CWriteRef ctx (OutputShape width)) : Circuit model ctx ctx :=
  foldBitRefs (model := model) output (List.ofFn (fun index => inputs (sourceIndex order index)))

/-- Decode the stored bit string through the same structural reference fold. -/
def into {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}
    (order : BitOrder) (input : CInputRef ctx (InputShape width))
    (output : CWriteRef ctx (OutputShape width)) : Circuit model ctx ctx :=
  intoFromBitRefs (model := model) order (fun bit => .bitsGet input bit) output

/-- Context retaining the real output word beside every existing runtime entry. -/
abbrev ResultCtx {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat)
    (key : StorageKey) (fresh : key ∉ ctx.keys) : RuntimeCtx kind :=
  ctx.addRetained key (OutputShape width) fresh

/-- Structural read of the retained output word. -/
def resultRef {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat)
    (key : StorageKey) (fresh : key ∉ ctx.keys) :
    CInputRef (ResultCtx ctx width key fresh) (OutputShape width) :=
  .storage (CStorageRef.retainedHead ctx key (OutputShape width) fresh)

/-- Allocate the output word, then run the actual decoder beside the older store. -/
def routine {model : ExecutionModel} [BitWord.Selected model]
    (ctx : RuntimeCtx model.kind) (width : Nat)
    (order : BitOrder) (input : CInputRef ctx (InputShape width))
    (key : StorageKey) (fresh : key ∉ ctx.keys) :
    Circuit model ctx (ResultCtx ctx width key fresh) :=
  .seq (.retain ctx key (OutputShape width) fresh)
    (into (model := model) order (input.underRetained key (OutputShape width) fresh)
      (CWriteRef.retainedHead ctx key (OutputShape width) fresh))

end

end QuantumAlg.ClassicalRoutines.TerminalDecode
