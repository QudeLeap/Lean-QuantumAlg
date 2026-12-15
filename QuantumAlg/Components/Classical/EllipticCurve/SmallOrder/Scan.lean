/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Cutoff
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Finish
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Complete
import all QuantumAlg.Components.Classical.EllipticCurve.PointEquality.Native
import Lean.Elab.Tactic.Omega

/-!
# A fixed-capacity classical scan of successive elliptic-curve points

The accumulator starts at infinity. Each active round compares it with the
actual target, latches a match, or adds the actual stored generator and
increments the scalar otherwise. A latched match makes
all subsequent rounds identities. The loop stores one fixed body regardless
of its public iteration bound. Modulus, curve coefficient, and both points
are runtime operands.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan

open Execution ClassicalWorkspace

noncomputable section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width capacity outputWidth : Nat}

/-- A point accumulator, one scalar cursor, and the shared comparison and match latch. -/
structure Scratch (ctx : RuntimeCtx kind) (width capacity : Nat) where
  current : CWriteRef ctx (PointShape width)
  counter : CWriteRef ctx (.unsignedWord capacity)
  found : CWriteRef ctx .bit

/-- Scratch cells remain live for initialization, every round, and final output packing. -/
def scratchShapes (width capacity : Nat) : List CShape :=
  [PointShape width, .unsignedWord capacity, .bit]

/-- The persistent scan cursor uses one nominal point, one scalar word, and one latch. -/
lemma scratchShapes_classicalBits (kind : ProblemKind) (width capacity : Nat) :
    ((scratchShapes width capacity).map (SpacePool.ofShape (kind := kind))).sum .classicalBits =
      2 * width + capacity + 2 := by
  simp [scratchShapes, PointShape, SpacePool.ofShape, CShape.bitWidth]
  omega

/-- The heterogeneous allocation supplies each distinct scan destination. -/
def scratchOfCells (cells : Cells ctx (scratchShapes width capacity)) :
    Scratch ctx width capacity :=
  ⟨cells.head.ref, cells.tail.head.ref, cells.tail.tail.head.ref⟩

/-- Read the same physical cell that a native instruction writes. -/
def read {shape : CShape} (cell : CWriteRef ctx shape) : CInputRef ctx shape :=
  .storage cell.toCStorageRef

/-- Reset the match latch using an actual Boolean instruction. -/
def clearFoundOp (scratch : Scratch ctx width capacity) :
    ClassicalOp (.product .bit .bit) .bit ctx ctx :=
  .bit .xor ctx (.product (read scratch.found) (read scratch.found)) scratch.found

/-- Advance the real scalar with the existing wrapping fixed-width instruction. -/
def incrementOp (scratch : Scratch ctx width capacity) :
    ClassicalOp (.unsignedWord capacity) (.unsignedWord capacity) ctx ctx :=
  .wordUnary .increment capacity ctx (read scratch.counter) scratch.counter

/-- Pack the preserved scalar cursor and match latch into the caller's optional output. -/
def finishOp (scratch : Scratch ctx width capacity)
    (output : CWriteRef ctx (.option (.unsignedWord capacity))) :
    ClassicalOp (.product .bit (.unsignedWord capacity))
      (.option (.unsignedWord capacity)) ctx ctx :=
  .packOption ctx (.product (read scratch.found) (read scratch.counter)) output

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

/-- Paid initialization establishes a zero scalar cursor, a false latch, and infinity. -/
def initialization (scratch : Scratch ctx width capacity) : Circuit model ctx ctx :=
  .seq (ConstantWord.circuit (model := model) scratch.counter 0)
    (.seq (BitWord.instruction (execution := model) (clearFoundOp scratch))
      (Add.Native.infinityInto (model := model) scratch.current))

/-- Complete classical addition and a paid increment advance one unmatched point. -/
def advance (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (generator : CInputRef ctx (PointShape width))
    (scratch : Scratch ctx width capacity) : Circuit model ctx ctx :=
  .seq (Add.Native.Runtime.addInto modulus curveA (read scratch.current) generator scratch.current)
    (BitWord.instruction (execution := model) (incrementOp scratch))

/-- Comparison writes the latch directly; a match retains the complete current cursor. -/
def search (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity) :
    Circuit model ctx ctx :=
  .seq (PointEquality.Native.compareInto (read scratch.current) target scratch.found)
    (.ifBit (read scratch.found) (.id ctx) (advance modulus curveA generator scratch))

/-- A latched match prevents every later iteration from overwriting its scalar or point. -/
def round (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity) :
    Circuit model ctx ctx :=
  .ifBit (read scratch.found) (.id ctx) (search modulus curveA generator target scratch)

/-- A public bound repeats one stored body and tests infinity before the first addition. -/
def loop (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity) :
    Circuit model ctx ctx :=
  .iterate (scanBound capacity) (round modulus curveA generator target scratch)

/-- Initialize, scan, then pack the actual first-match result. -/
def body (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth))) : Circuit model ctx ctx :=
  .seq (initialization scratch)
    (.seq (loop modulus curveA generator target scratch)
      (Finish.into (read scratch.found) (read scratch.counter) output))

/-- Equal output and cursor capacities recover the original final pack exactly. -/
lemma body_same (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (output : CWriteRef ctx (.option (.unsignedWord capacity))) :
    body (model := model) modulus curveA generator target scratch output =
      Circuit.seq (initialization scratch)
        (.seq (loop modulus curveA generator target scratch)
          (BitWord.instruction (execution := model) (finishOp scratch output))) := by
  unfold body
  rw [Finish.into_same]
  rfl

/-- Real lexical allocation isolates the complete scan cursor from every caller input. -/
def into (capacity : Nat) (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth))) : Circuit model ctx ctx :=
  withCells ctx (scratchShapes width capacity) fun cells _ transport _ =>
    body (transport.liftWrite modulus) (transport.liftInput curveA)
      (transport.liftInput generator) (transport.liftInput target) (scratchOfCells cells)
      (transport.liftWrite output)

/-- The equal-width instance is exactly the original allocated scan and native final pack. -/
lemma into_same (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width))
    (output : CWriteRef ctx (.option (.unsignedWord capacity))) :
    into (model := model) capacity modulus curveA generator target output =
      withCells ctx (scratchShapes width capacity) (fun cells _ transport _ =>
        Circuit.seq (initialization (scratchOfCells cells))
          (.seq (loop (transport.liftWrite modulus) (transport.liftInput curveA)
            (transport.liftInput generator) (transport.liftInput target) (scratchOfCells cells))
            (BitWord.instruction (execution := model)
              (finishOp (scratchOfCells cells) (transport.liftWrite output))))) := by
  unfold into
  congr 1
  funext inner cells distinct transport separated
  exact body_same _ _ _ _ _ _

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan
