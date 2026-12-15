/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.ConstantWord.Circuit
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate
import all QuantumAlg.Util.Nat.SuccessParameters

/-!
# A paid decision between bounded classical search and quantum recovery

A public scalar capacity determines the search bound. The circuit loads that
bound into a fresh word, compares it with the stored order, and complements the
comparison bit. Both operands have one extra bit so the capacity endpoint is
representable. The order is read at execution time.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder

open Execution ClassicalWorkspace

noncomputable section

/-- The order cutoff used with the four-extra-bit sampling width. -/
def cutoff (capacity : Nat) : Nat := SuccessParameters.subgroupCutoff capacity

/-- The number of points visited by the bounded classical search. -/
def scanBound (capacity : Nat) : Nat := SuccessParameters.smallScanBound capacity

/-- An order within the declared capacity satisfies exactly the intended cutoff test. -/
lemma order_le_scanBound_iff (capacity order : Nat) (bounded : order ≤ 2 ^ capacity) :
    order ≤ scanBound capacity ↔ order ≤ cutoff capacity := by
  constructor
  · intro small
    exact small.trans (Nat.min_le_left _ _)
  · intro small
    exact le_min small bounded

/-- The bound, including the full capacity endpoint, fits the actual comparison word. -/
lemma scanBound_lt_wordModulus (capacity : Nat) :
    scanBound capacity < 2 ^ (capacity + 1) := by
  have upper : scanBound capacity ≤ 2 ^ capacity := Nat.min_le_right _ _
  have positive : 0 < 2 ^ capacity := pow_pos (by decide) _
  rw [pow_succ]
  omega

namespace Cutoff

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {capacity : Nat}

/-- Read the actual Boolean destination. -/
def flagRead (output : CWriteRef ctx .bit) : CInputRef ctx .bit :=
  .storage output.toCStorageRef

/-- The paid comparison detects precisely orders above the stored search bound. -/
def compareOp (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (bound : CWriteRef ctx (.unsignedWord (capacity + 1))) (output : CWriteRef ctx .bit) :
    ClassicalOp (.product (.unsignedWord (capacity + 1))
      (.unsignedWord (capacity + 1))) .bit ctx ctx :=
  .wordBinary .lessThan (capacity + 1) ctx
    (.product (ConstantWord.targetRead bound) order) output

/-- Complement the actual comparison result in its original cell. -/
def complementOp (output : CWriteRef ctx .bit) : ClassicalOp .bit .bit ctx ctx :=
  .bit .not ctx (flagRead output) output

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

/-- Two paid instructions produce the non-strict small-order decision. -/
def decision (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (bound : CWriteRef ctx (.unsignedWord (capacity + 1))) (output : CWriteRef ctx .bit) :
    Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (compareOp order bound output))
    (BitWord.instruction (execution := model) (complementOp output))

/-- The native loader materializes the bound before either comparison instruction runs. -/
def body (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (bound : CWriteRef ctx (.unsignedWord (capacity + 1))) (output : CWriteRef ctx .bit) :
    Circuit model ctx ctx :=
  .seq (ConstantWord.circuit (model := model) bound (scanBound capacity))
    (decision order bound output)

/-- One lexical word contains the bound throughout the paid decision. -/
def scratchShapes (capacity : Nat) : List CShape := [.unsignedWord (capacity + 1)]

/-- Allocate and release the bound word around the actual order comparison. -/
def into (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (output : CWriteRef ctx .bit) : Circuit model ctx ctx :=
  withCells ctx (scratchShapes capacity) fun cells _ transport _ =>
    body (transport.liftInput order) cells.head.ref (transport.liftWrite output)

end Cutoff

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder
