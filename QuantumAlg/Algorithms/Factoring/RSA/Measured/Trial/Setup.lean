/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Execution
import all QuantumAlg.Components.Classical.Modular.NativePower.Target.Construction
import all QuantumAlg.Core.Execution.Classical.Composition.Record
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Source.Context

/-! # Actual paid RSA trial setup and its complete typed Store record -/

namespace QuantumAlg.Factoring.RSA.Measured.Trial

noncomputable section

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ClassicalAlgorithms.Modular

private abbrev Model := ShortDLP.CompiledMAU.Recycling.model

variable {ctx : RuntimeCtx .quantum} {N : Nat}

/-- The real caller-owned cells read and written by one trial's input setup. -/
structure Cells (ctx : RuntimeCtx .quantum) (N : Nat) where
  generator : CWriteRef ctx (.unsignedWord (arithmeticBits N))
  exponent : CWriteRef ctx (.unsignedWord (arithmeticBits N + 1))
  encodedGenerator : CWriteRef ctx (.canonicalResidue (arithmeticBits N))
  target : CWriteRef ctx (.unsignedWord (arithmeticBits N))

private abbrev readCell {shape : CShape} (cell : CWriteRef ctx shape) :
    CInputRef ctx shape := .storage cell.toCStorageRef

/-- The complete actual classical setup, with the original target computed from real operands. -/
def setup (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef ctx (ParameterShape N)) (cells : Cells ctx N) :
    Circuit Model ctx ctx :=
  Modular.NativePower.Target.code (model := Model) (modulusBits N) (arithmeticBits N)
    modulus (.first parameter) cells.generator cells.encodedGenerator cells.exponent cells.target

/-- The exact paid setup record, including the runtime exponent-bit decisions. -/
def setupStep (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef ctx (ParameterShape N)) (cells : Cells ctx N)
    (before : Store ctx) : Store ctx × (setup modulus parameter cells).Path :=
  let generator := BitWord.instructionStep (execution := Model)
    (Modular.NativePower.Target.resizedBase (model := Model) (modulusBits N) (arithmeticBits N)
      (.first parameter) cells.generator) before
  let encoded := BitWord.instructionStep (execution := Model)
    (Modular.NativePower.Target.canonicalBase (model := Model) (arithmeticBits N)
      (readCell cells.generator) cells.encodedGenerator) generator.1
  let decremented := BitWord.instructionStep (execution := Model)
    (Modular.NativePower.Target.subtractOne (model := Model) (arithmeticBits N) modulus
      cells.exponent) encoded.1
  let exponent := BitWord.instructionStep (execution := Model)
    (Modular.NativePower.Target.halveExponent (model := Model) (arithmeticBits N) cells.exponent)
    decremented.1
  let target := Modular.NativePower.Runtime.intoStep (model := Model) modulus
    (readCell cells.encodedGenerator) (readCell cells.exponent) cells.target exponent.1
  (target.1, (generator.2, (encoded.2, (decremented.2, (exponent.2, target.2)))))

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {ctx : RuntimeCtx .quantum} {N : Nat}
  (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
  (parameter : CInputRef ctx (ParameterShape N)) (cells : Cells ctx N)

/-- The deterministic classical setup retains the complete Reference and actual path. -/
lemma setup_execute (environment : Model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (Model.HiddenState × History)) :
    (setup modulus parameter cells).execute environment Reference state =
      state.mapClassical (fun entry =>
        let next := setupStep modulus parameter cells entry.1
        (next.1, (entry.2.1, (entry.2.2, next.2)))) := by
  simp only [setup, Modular.NativePower.Target.code, Circuit.execute_seq,
    BitWord.bitWord_instruction_execute, Modular.NativePower.Runtime.nativePower_into_execute,
    State.mapHistory, ExecutionState.executionState_mapClassical_comp_instances]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Names for the four written operand cells. -/
inductive OperandCell
  | generator | exponent | encoding | target
deriving DecidableEq

/-- The physical keys of the actual wired operand cells. -/
def operandKey : OperandCell → StorageKey
  | .generator => cells.generator.key
  | .exponent => cells.exponent.key
  | .encoding => cells.encodedGenerator.key
  | .target => cells.target.key

/-- The actual paid setup changes no read outside its four physically written keys. -/
lemma setup_read_other (before : Store ctx) {shape : CShape} (other : CInputRef ctx shape)
    (free : ∀ which, operandKey cells which ∉ other.storageKeys) :
    (setupStep modulus parameter cells before).1.read other = before.read other := by
  let width := arithmeticBits N
  let resize := Modular.NativePower.Target.resizedBase (model := Model) (modulusBits N) width
    (.first parameter) cells.generator
  let encode := Modular.NativePower.Target.canonicalBase (model := Model) width
    (readCell cells.generator) cells.encodedGenerator
  let subtract := Modular.NativePower.Target.subtractOne (model := Model) width
    modulus cells.exponent
  let halve := Modular.NativePower.Target.halveExponent (model := Model) width cells.exponent
  let resized := before.applyOp resize
  let encoded := resized.applyOp encode
  let decremented := encoded.applyOp subtract
  let initialized := decremented.applyOp halve
  calc
    _ = initialized.read other :=
      Modular.NativePower.Runtime.nativePower_into_read_other (model := Model)
        modulus (readCell cells.encodedGenerator) (readCell cells.exponent)
        cells.target initialized other (free .target)
    _ = decremented.read other :=
      Store.read_applyOp_of_not_mem_storageKeys decremented halve other (free .exponent)
    _ = encoded.read other :=
      Store.read_applyOp_of_not_mem_storageKeys encoded subtract other (free .exponent)
    _ = resized.read other :=
      Store.read_applyOp_of_not_mem_storageKeys resized encode other (free .encoding)
    _ = before.read other :=
      Store.read_applyOp_of_not_mem_storageKeys before resize other (free .generator)

end

end QuantumAlg.Factoring.RSA.Measured.Trial
