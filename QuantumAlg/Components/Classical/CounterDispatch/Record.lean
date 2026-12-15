/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Circuit

/-!
# Actual native prefix and path injection before one fixed child

This is semantic bookkeeping for the same fixed counter program. Every prefix
step is the actual selected native instruction record. The only stored child
reference is an index into the original fixed arm list; no Circuit is built
from a Store, and no quantum child is replaced by a classical evaluation.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch

noncomputable section

open Execution

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width : Nat}

/-- The real native prefix either reaches one stored child or finishes the all-false path. -/
inductive Selection (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    (arms : List (Circuit model ctx ctx false)) : Type 1 where
  | missing (store : Store ctx) (path : (chain tag counter test arms).Path)
  | hit (index : Fin arms.length) (store : Store ctx)
      (inject : (arms.get index).Path → (chain tag counter test arms).Path)

def selectionIndex {tag : CInputRef ctx (.unsignedWord width)}
    {counter : CWriteRef ctx (.unsignedWord width)} {test : CWriteRef ctx .bit}
    {arms : List (Circuit model ctx ctx false)} (result : Selection tag counter test arms) :
    Option (Fin arms.length) :=
  match result with
  | .missing _ _ => none
  | .hit index _ _ => some index

def selectionStore {tag : CInputRef ctx (.unsignedWord width)}
    {counter : CWriteRef ctx (.unsignedWord width)} {test : CWriteRef ctx .bit}
    {arms : List (Circuit model ctx ctx false)} (result : Selection tag counter test arms) :
    Store ctx :=
  match result with
  | .missing store _ => store
  | .hit _ store _ => store

/-- Read the actual equality output and record only the real native prefix before a child. -/
def selectRecord (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit) :
    (arms : List (Circuit model ctx ctx false)) → Store ctx → Selection tag counter test arms
  | [], store => .missing store ()
  | arm :: rest, store =>
      let compared := Native.step (model := model) (allowAllocation := false)
        (compareOp tag counter test) store
      if (compared.1.read (readBit test)).toBool then
        .hit ⟨0, by simp only [List.length_cons]; omega⟩ compared.1
          (fun child => (compared.2, Sum.inl child))
      else
        let increased := Native.step (model := model) (allowAllocation := false)
          (incrementOp counter) compared.1
        match selectRecord tag counter test rest increased.1 with
        | .missing after path => .missing after (compared.2, Sum.inr (increased.2, path))
        | .hit index before inject =>
            .hit index.succ before (fun child =>
              (compared.2, Sum.inr (increased.2, inject child)))

end

end QuantumAlg.ClassicalRoutines.CounterDispatch
