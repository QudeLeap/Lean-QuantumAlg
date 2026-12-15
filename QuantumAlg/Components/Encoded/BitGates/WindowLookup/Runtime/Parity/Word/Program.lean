/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Semantics
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Fold

/-! # Allocation-free word parity on one actual row entry and one decoded mask -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

abbrev Model (oracles : OracleModel) (services : ClassicalOracleModel) :=
  ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

/-- An allocation-free piece of native code with its entire executed classical record. -/
structure Block (ctx : RuntimeCtx .quantum) (oracles : OracleModel)
    (services : ClassicalOracleModel) where
  code : Circuit (Model oracles services) ctx ctx false
  record : Store ctx → Store ctx × code.Path
  executes : ∀ (environment : (Model oracles services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)),
    code.execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := record entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2))))

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

def instruction {input output : CShape} (op : ClassicalOp input output ctx ctx) :
    Block ctx oracles services where
  code := MaskParity.instruction op
  record := MaskParity.instructionStep op
  executes := RuntimeParity.instruction_execute op

def Block.seq (first second : Block ctx oracles services) : Block ctx oracles services where
  code := first.code.seq second.code
  record := Circuit.sequenceStoreRecord first.code second.code first.record second.record
  executes := fun environment =>
    Circuit.execute_sequenceStoreRecord first.code second.code environment
      first.record second.record (first.executes environment) (second.executes environment)

/-- The mask and divisors are shared read-only inputs across both address halves. -/
structure Registers (extra : Nat) (ctx : RuntimeCtx .quantum) where
  mask : CInputRef ctx (.unsignedWord (extra + 3))
  divisor : Fin (passes extra) → CInputRef ctx (.unsignedWord (extra + 3))
  accumulator : CWriteRef ctx (.unsignedWord (extra + 3))
  shifted : CWriteRef ctx (.unsignedWord (extra + 3))

namespace Registers

variable {extra : Nat} (regs : Registers extra ctx)

def current : CInputRef ctx (.unsignedWord (extra + 3)) := .storage regs.accumulator.toCStorageRef

def loadOp (table : CInputRef ctx (.unsignedWord (extra + 3))) :=
  ClassicalOp.wordBinary .bitAnd (extra + 3) ctx (.product table regs.mask) regs.accumulator

def shiftOp :=
  ClassicalOp.wordUnary .shiftRight (extra + 3) ctx regs.current regs.shifted

def divideOp (index : Fin (passes extra)) :=
  ClassicalOp.wordBinary .quotient (extra + 3) ctx
    (.product regs.current (regs.divisor index)) regs.shifted

def xorOp :=
  ClassicalOp.wordBinary .bitXor (extra + 3) ctx
    (.product regs.current (.storage regs.shifted.toCStorageRef)) regs.accumulator

def saveOp (temporary : CWriteRef ctx .bit) :=
  ClassicalOp.bit .copy ctx (wordBit regs.current (Fin.last (extra + 2))) temporary

/-- On a shared output key the original last step XORs the bit with itself. Select the
second input by static wiring so that the coincident destination is cleared as well. -/
def outputOp (parity temporary : CWriteRef ctx .bit) :=
  ClassicalOp.bit .xor ctx (.product (wordBit regs.current 0)
    (wordBit regs.current (if parity.key = temporary.key then 0 else midpoint extra))) parity

def start (table : CInputRef ctx (.unsignedWord (extra + 3))) : Block ctx oracles services :=
  (instruction (regs.loadOp table)).seq
    ((instruction regs.shiftOp).seq (instruction regs.xorOp))

def reduce (index : Fin (passes extra)) : Block ctx oracles services :=
  (instruction (regs.divideOp index)).seq (instruction regs.xorOp)

def finish (parity temporary : CWriteRef ctx .bit) : Block ctx oracles services :=
  (instruction (regs.saveOp temporary)).seq (instruction (regs.outputOp parity temporary))

/-- Prefix of the shift-XOR tree, including the initial AND and shift by one. -/
def stages (table : CInputRef ctx (.unsignedWord (extra + 3))) :
    (n : Nat) → n ≤ passes extra → Block ctx oracles services
  | 0, _ => regs.start table
  | n + 1, h => (stages table n (by omega)).seq (regs.reduce ⟨n, h⟩)

def program (table : CInputRef ctx (.unsignedWord (extra + 3)))
    (parity temporary : CWriteRef ctx .bit) : Block ctx oracles services :=
  (regs.stages table (passes extra) le_rfl).seq (regs.finish parity temporary)

end Registers

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word
