/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Seed.Value
import all QuantumAlg.Components.Classical.BitWidth.Size.Correctness
import all QuantumAlg.Components.Classical.CounterDispatch.Native
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record

/-! # Paid seed-bit copies and constants in four real writable cells -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed

noncomputable section

open Execution ClassicalRoutines

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

omit [BitWord.Selected model] in
/-- Each valid low bit is read before the actual output overwrite, in MSB-indexed storage. -/
lemma copy_lowBit_read (w : Nat) (input : CInputRef ctx (.unsignedWord (w + 1)))
    (output : CWriteRef ctx .bit) (index : Fin (w + 1)) (store : Store ctx) :
    ((store.applyOp (BitWidth.Size.copyOp w input output index.rev)).read
      (BitWidth.Size.readBit output)).toBool = (store.read input).toNat.testBit index.val := by
  have actual := BitWidth.Size.copy_read w input output index.rev store
  have address : (w + 1) - 1 - index.rev.val = index.val := by
    rw [Fin.val_rev]
    have bound := index.isLt
    omega
  exact actual.trans (congrArg (fun position => (store.read input).toNat.testBit position) address)

omit [BitWord.Selected model] in
/-- A requested position outside the actual finite source word is zero. -/
lemma absent_lowBit (w : Nat) (input : CInputRef ctx (.unsignedWord (w + 1)))
    (index : Nat) (outside : w + 1 ≤ index) (store : Store ctx) :
    (store.read input).toNat.testBit index = false :=
  Nat.testBit_lt_two_pow ((store.read input).toNat_lt.trans_le
    (Nat.pow_le_pow_right Nat.zero_lt_two outside))

omit [BitWord.Selected model] in
/-- Self-XOR then NOT writes one even when both operations read and overwrite the same cell. -/
lemma clear_then_one_read (output : CWriteRef ctx .bit) (store : Store ctx) :
    (((store.applyOp (BitWidth.Size.clearBitOp output)).applyOp
      (BitWidth.Size.invertFoundOp output)).read (BitWidth.Size.readBit output)).toBool = true := by
  exact (BitWidth.Size.invertFound_read output
    (store.applyOp (BitWidth.Size.clearBitOp output))).trans
      (congrArg Bool.not (BitWidth.Size.clearBit_read output store))

/-- Fixed native instructions write one seed bit; missing source bits are actually cleared. -/
def loadLeaf (w : Nat) (input : CInputRef ctx (.unsignedWord (w + 1)))
    (output : CWriteRef ctx .bit) (index : Fin 4) :
    Circuit model ctx ctx false :=
  if index.val < 3 then
    if present : index.val < w + 1 then
      CounterDispatch.Native.leaf
        (BitWidth.Size.copyOp w input output (⟨index.val, present⟩ : Fin (w + 1)).rev)
    else CounterDispatch.Native.leaf (BitWidth.Size.clearBitOp output)
  else
    (CounterDispatch.Native.leaf (BitWidth.Size.clearBitOp output)).seq
      (CounterDispatch.Native.leaf (BitWidth.Size.invertFoundOp output))

/-- All four cells are written by real operations, with the actual preceding Store at each step. -/
def loadBits (w : Nat) (input : CInputRef ctx (.unsignedWord (w + 1)))
    (outputs : Fin 4 → CWriteRef ctx .bit) :
    Circuit model ctx ctx false :=
  Circuit.forRange 4 fun index => loadLeaf w input (outputs index) index

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed
