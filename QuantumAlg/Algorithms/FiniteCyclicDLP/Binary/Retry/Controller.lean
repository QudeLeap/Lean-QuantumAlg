/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Integer
import all QuantumAlg.Components.Classical.ConstantWord.Circuit
import all QuantumAlg.Core.Execution.Trace
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Size

/-!
# Typed classical controller for the capped retry count

The supplied order is copied from its actual runtime reference. A statically
bounded prime schedule loads each small prime, tests actual divisibility, and
updates the two accumulators using existing charged word operations. One fixed
repeated body checks the scaled failure power and advances the two power
accumulators and the count until the first passing comparison.
-/

namespace QuantumAlg.FiniteCyclicDLP.Binary.RetryController

open Execution ClassicalRoutines

noncomputable section

/-- Width for a base including the upper endpoint of the order register. -/
def baseBits (width phaseWidth : Nat) : Nat :=
  2 * phaseWidth + width + 3

/-- Width for either power accumulator or the scaled comparison. -/
def powerBits (width phaseWidth : Nat) : Nat :=
  baseBits width phaseWidth * retryCapacity width + 2

/-- The cursor can reach the full retry capacity. -/
def countBits (width : Nat) : Nat := Nat.size (retryCapacity width)

/-- The prime schedule depends on the public width alone. The actual order
selects only the two fixed update arms. -/
def smallPrimes (width : Nat) : List Nat :=
  (List.range (2 * width + 1)).filter fun p => decide (Nat.Prime p)

variable {kind : ProblemKind}

/-- Each operand or intermediate value has a real writable classical cell. -/
structure Frame (ctx : RuntimeCtx kind) (width phaseWidth : Nat) where
  loadedOrder : CWriteRef ctx (.unsignedWord (powerBits width phaseWidth))
  numerator : CWriteRef ctx (.unsignedWord (powerBits width phaseWidth))
  denominator : CWriteRef ctx (.unsignedWord (powerBits width phaseWidth))
  prime : CWriteRef ctx (.unsignedWord (powerBits width phaseWidth))
  scratch : CWriteRef ctx (.unsignedWord (powerBits width phaseWidth))
  zero : CWriteRef ctx (.unsignedWord (powerBits width phaseWidth))
  three : CWriteRef ctx (.unsignedWord (powerBits width phaseWidth))
  miss : CWriteRef ctx (.unsignedWord (powerBits width phaseWidth))
  missPower : CWriteRef ctx (.unsignedWord (powerBits width phaseWidth))
  denominatorPower : CWriteRef ctx (.unsignedWord (powerBits width phaseWidth))
  running : CWriteRef ctx .bit
  count : CWriteRef ctx (.unsignedWord (countBits width))

/-- Logical names retain the actual storage identity of each operand. -/
def Frame.keys {ctx : RuntimeCtx kind} {width phaseWidth : Nat}
    (frame : Frame ctx width phaseWidth) : List StorageKey :=
  [frame.loadedOrder.key, frame.numerator.key, frame.denominator.key, frame.prime.key,
    frame.scratch.key, frame.zero.key, frame.three.key, frame.miss.key, frame.missPower.key,
    frame.denominatorPower.key, frame.running.key, frame.count.key]

private def read {ctx : RuntimeCtx kind} {shape : CShape}
    (cell : CWriteRef ctx shape) : CInputRef ctx shape := .storage cell.toCStorageRef

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width phaseWidth : Nat}

private def binaryOp (opcode : Resource.WordBinaryOpcode) {bits : Nat}
    (left right : CWriteRef ctx (.unsignedWord bits))
    (out : CWriteRef ctx (opcode.outputShape bits)) :
    ClassicalOp (.product (.unsignedWord bits) (.unsignedWord bits))
      (opcode.outputShape bits) ctx ctx :=
  .wordBinary opcode bits ctx (.product (read left) (read right)) out

private def binary (opcode : Resource.WordBinaryOpcode) {bits : Nat}
    (left right : CWriteRef ctx (.unsignedWord bits))
    (out : CWriteRef ctx (opcode.outputShape bits)) : Circuit model ctx ctx :=
  BitWord.instruction (execution := model) (binaryOp opcode left right out)

private def unaryOp (opcode : Resource.WordUnaryOpcode) {bits : Nat}
    (out : CWriteRef ctx (.unsignedWord bits)) :
    ClassicalOp (.unsignedWord bits) (.unsignedWord bits) ctx ctx :=
  .wordUnary opcode bits ctx (read out) out

private def unary (opcode : Resource.WordUnaryOpcode) {bits : Nat}
    (out : CWriteRef ctx (.unsignedWord bits)) : Circuit model ctx ctx :=
  BitWord.instruction (execution := model) (unaryOp opcode out)

private def load {bits : Nat} (out : CWriteRef ctx (.unsignedWord bits))
    (value : Nat) : Circuit model ctx ctx :=
  (binary .bitXor out out out).seq
    (ConstantWord.fold out (List.ofFn (ConstantWord.constantBits (Nat.size value) value)))

private def primeUpdate (frame : Frame ctx width phaseWidth) : Circuit model ctx ctx :=
  (binary .mulLow frame.denominator frame.prime frame.denominator).seq
    ((unary .decrement frame.prime).seq
      (binary .mulLow frame.numerator frame.prime frame.numerator))

/-- Read the actual remainder and update only when the small prime divides
the originally loaded order. -/
def primeRound (frame : Frame ctx width phaseWidth) (prime : Nat) : Circuit model ctx ctx :=
  (load frame.prime prime).seq
    ((binary .remainder frame.loadedOrder frame.prime frame.scratch).seq
      ((binary .equal frame.scratch frame.zero frame.running).seq
        (.ifBit (read frame.running) (primeUpdate frame) (.id ctx))))

private def scanPrimes (frame : Frame ctx width phaseWidth) : List Nat → Circuit model ctx ctx
  | [] => .id ctx
  | prime :: rest => (primeRound frame prime).seq (scanPrimes frame rest)

/-- Both unreduced fraction accumulators use the same actual source order. -/
def fraction (order : CInputRef ctx (.unsignedWord (width + 1)))
    (frame : Frame ctx width phaseWidth) : Circuit model ctx ctx :=
  (BitWord.instruction (execution := model)
    (.wordResize (width + 1) (powerBits width phaseWidth) ctx order frame.loadedOrder)).seq
    ((binary .mulLow frame.loadedOrder frame.loadedOrder frame.numerator).seq
      ((load frame.denominator (4 * (2 ^ phaseWidth) ^ 2)).seq
        ((load frame.zero 0).seq
          (scanPrimes frame (smallPrimes width)))))

private def setRunningOp (frame : Frame ctx width phaseWidth) : ClassicalOp .bit .bit ctx ctx :=
  .bit .not ctx (.wordBitGet (read frame.zero) ⟨0, by
    unfold powerBits
    omega⟩) frame.running

private def powersStart (frame : Frame ctx width phaseWidth) : Circuit model ctx ctx :=
  (binary .sub frame.denominator frame.numerator frame.miss).seq
    ((load frame.three 3).seq
      ((load frame.missPower 1).seq
        ((load frame.denominatorPower 1).seq
          ((load frame.count 0).seq
            (BitWord.instruction (execution := model) (setRunningOp frame))))))

private def advance (frame : Frame ctx width phaseWidth) : Circuit model ctx ctx :=
  (binary .mulLow frame.missPower frame.miss frame.missPower).seq
    ((binary .mulLow frame.denominatorPower frame.denominator frame.denominatorPower).seq
      (unary .increment frame.count))

private def compare (frame : Frame ctx width phaseWidth) : Circuit model ctx ctx :=
  (binary .mulLow frame.three frame.missPower frame.scratch).seq
    ((binary .lessThan frame.denominatorPower frame.scratch frame.running).seq
      (.ifBit (read frame.running) (advance frame) (.id ctx)))

/-- Once the first comparison passes, every subsequent iteration is an
identity. Every active comparison charges its scaling and less-than test. -/
def retryRound (frame : Frame ctx width phaseWidth) : Circuit model ctx ctx :=
  .ifBit (read frame.running) (compare frame) (.id ctx)

/-- The bounded controller writes the retry count into its real count word. -/
def into (order : CInputRef ctx (.unsignedWord (width + 1)))
    (frame : Frame ctx width phaseWidth) : Circuit model ctx ctx :=
  (fraction order frame).seq
    ((powersStart frame).seq (.iterate (retryCapacity width) (retryRound frame)))

end

end QuantumAlg.FiniteCyclicDLP.Binary.RetryController
