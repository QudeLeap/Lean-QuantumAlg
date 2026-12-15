/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Frame
import all QuantumAlg.Components.Classical.BitWidth.Size.Scope

/-!
# Actual lexical ownership around paid size extraction and fixed counter dispatch

The original payload, including the real borrowed modulus input, remains the
same context for each fixed allocation-free child. A real tag workspace is
created first. Size.Scope's two bit workspaces are cleaned and popped before
the counter and test are allocated. The counter program clears its two cells
before their pops; a final paid word self-XOR clears the tag before its pop.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch.Scope

open Execution

noncomputable section

abbrev sourceWidth (capacity : Nat) := capacity + 1
abbrev controlWidth (capacity : Nat) := (sourceWidth capacity).size

/-- The original input remains a real readable reference in the tag-extended context. -/
def inputInTag {kind : ProblemKind} {ctx : RuntimeCtx kind} (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (sourceWidth capacity))) :
    CInputRef (Frame.tagCtx ctx (controlWidth capacity))
      (.unsignedWord (sourceWidth capacity)) :=
  input.underWorkspace (Frame.tagKey ctx) (.unsignedWord (controlWidth capacity))
    ctx.canonicalFreshKey_fresh

def tagInTag {kind : ProblemKind} {ctx : RuntimeCtx kind} (capacity : Nat) :
    CWriteRef (Frame.tagCtx ctx (controlWidth capacity)) (.unsignedWord (controlWidth capacity)) :=
  CWriteRef.workspaceHead ctx (Frame.tagKey ctx) (.unsignedWord (controlWidth capacity))
    ctx.canonicalFreshKey_fresh

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

/-- All stored arms have exactly the original payload; the three actual controls are protected. -/
def inner (capacity : Nat)
    (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false) :
    Circuit model (Frame.context ctx (controlWidth capacity))
      (Frame.context ctx (controlWidth capacity)) false :=
  CounterDispatch.code (sourceWidth capacity)
    (readWord (Frame.tagRef ctx (controlWidth capacity)))
    (Frame.counterRef ctx (controlWidth capacity)) (Frame.testRef ctx (controlWidth capacity))
    (fun index => Frame.body (controlWidth capacity) (arms index))

/-- The real counter and test workspace nodes own exactly the supplied dispatch controls. -/
def counterScope (capacity : Nat)
    (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false) :
    Circuit model (Frame.tagCtx ctx (controlWidth capacity))
      (Frame.tagCtx ctx (controlWidth capacity)) :=
  .workspace (Frame.tagCtx ctx (controlWidth capacity))
    (Frame.counterKey ctx (controlWidth capacity)) (.unsignedWord (controlWidth capacity))
    (Frame.tagCtx ctx (controlWidth capacity)).canonicalFreshKey_fresh
    (.workspace (Frame.counterCtx ctx (controlWidth capacity))
      (Frame.testKey ctx (controlWidth capacity)) .bit
      (Frame.counterCtx ctx (controlWidth capacity)).canonicalFreshKey_fresh
      (.embed (ContextEmbedding.identity (Frame.context ctx (controlWidth capacity)))
        (inner capacity arms)))

/-- One paid size extractor and one fixed linear dispatcher share the same real tag. -/
def code (capacity : Nat) (input : CInputRef ctx (.unsignedWord (sourceWidth capacity)))
    (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false) : Circuit model ctx ctx :=
  .workspace ctx (Frame.tagKey ctx) (.unsignedWord (controlWidth capacity))
    ctx.canonicalFreshKey_fresh
    (.seq (BitWidth.Size.Scope.code capacity (inputInTag capacity input) (tagInTag capacity))
      (.seq (counterScope capacity arms) (Native.leaf (clearWordOp (tagInTag capacity)))))

end

end QuantumAlg.ClassicalRoutines.CounterDispatch.Scope
