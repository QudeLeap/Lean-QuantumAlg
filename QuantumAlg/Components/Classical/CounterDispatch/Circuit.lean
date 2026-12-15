/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Native

/-!
# Paid candidate-counter selection of fixed finite arms

Each stored arm is preceded by a real equality between the tag and candidate
counter. A true test executes that arm and returns; the false arm performs a
real increment and enters the next fixed test. The program stores only the
linear finite arm family and never enumerates all values of the source word.
Counter/test initialization and cleanup are actual selected native leaves.
The owning framed composer supplies the actual distinct cells and lifetime.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch

noncomputable section

open Execution

variable {kind : ProblemKind} {ctx : RuntimeCtx kind}

def readWord {width : Nat} (word : CWriteRef ctx (.unsignedWord width)) :
    CInputRef ctx (.unsignedWord width) := .storage word.toCStorageRef

def readBit (bit : CWriteRef ctx .bit) : CInputRef ctx .bit := .storage bit.toCStorageRef

def clearWordOp {width : Nat} (word : CWriteRef ctx (.unsignedWord width)) :
    ClassicalOp (.product (.unsignedWord width) (.unsignedWord width))
      (.unsignedWord width) ctx ctx :=
  .wordBinary .bitXor width ctx (.product (readWord word) (readWord word)) word

def clearBitOp (bit : CWriteRef ctx .bit) :
    ClassicalOp (.product .bit .bit) .bit ctx ctx :=
  .bit .xor ctx (.product (readBit bit) (readBit bit)) bit

def compareOp {width : Nat} (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit) :
    ClassicalOp (.product (.unsignedWord width) (.unsignedWord width)) .bit ctx ctx :=
  .wordBinary .equal width ctx (.product tag (readWord counter)) test

def incrementOp {width : Nat} (counter : CWriteRef ctx (.unsignedWord width)) :
    ClassicalOp (.unsignedWord width) (.unsignedWord width) ctx ctx :=
  .wordUnary .increment width ctx (readWord counter) counter

variable {model : ExecutionModel} [BitWord.Selected model] {caller : RuntimeCtx model.kind}

/-- The last false path is identity; every successful test returns from the chain directly. -/
def chain {width : Nat} (tag : CInputRef caller (.unsignedWord width))
    (counter : CWriteRef caller (.unsignedWord width)) (test : CWriteRef caller .bit) :
    List (Circuit model caller caller false) → Circuit model caller caller false
  | [] => .id caller
  | arm :: rest =>
      .seq (Native.leaf (compareOp tag counter test))
        (.ifBit (readBit test) arm
          (.seq (Native.leaf (incrementOp counter)) (chain tag counter test rest)))

def initialization {width : Nat} (counter : CWriteRef caller (.unsignedWord width))
    (test : CWriteRef caller .bit) : Circuit model caller caller false :=
  .seq (Native.leaf (clearWordOp counter)) (Native.leaf (clearBitOp test))

def cleanup {width : Nat} (counter : CWriteRef caller (.unsignedWord width))
    (test : CWriteRef caller .bit) : Circuit model caller caller false :=
  .seq (Native.leaf (clearBitOp test)) (Native.leaf (clearWordOp counter))

/-- All zero-through-limit arms are fixed before runtime; every native control operation is paid. -/
def code {width : Nat} (limit : Nat) (tag : CInputRef caller (.unsignedWord width))
    (counter : CWriteRef caller (.unsignedWord width)) (test : CWriteRef caller .bit)
    (arms : Fin (limit + 1) → Circuit model caller caller false) :
    Circuit model caller caller false :=
  .seq (initialization counter test)
    (.seq (chain tag counter test (List.ofFn arms)) (cleanup counter test))

end

end QuantumAlg.ClassicalRoutines.CounterDispatch
