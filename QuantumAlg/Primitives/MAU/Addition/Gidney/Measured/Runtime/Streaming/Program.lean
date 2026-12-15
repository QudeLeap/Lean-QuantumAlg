/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Streaming
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Offset.Execution

/-!
# Actual stored-offset streaming with the original physical vents

Only arithmetic positions choose syntax. Each runtime offset bit selects two
stored native arms. The preceding carry is extracted and physically measured
and reset before the next carry is finished. All original systems and actual
outcome cells remain in the same caller context.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Streaming

noncomputable section

open Execution EncodedBit

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- A fixed arithmetic position identifies an original native stage or physical vent. -/
inductive Atom (width : Nat) where
  | compute (index : Fin (width - 1))
  | extract (index : Fin (width - 1))
  | vent (index : Fin (width - 1)) (positive : 0 < index.val)
  | finish (index : Fin (width - 1))

/-- The old instruction at the same position, used only to state its semantic action. -/
def selectedInstruction (layout : Layout encoding width) (wide : 2 ≤ width)
    (constant : BitVec width) : Atom width → Instruction encoding (width - 2)
  | .compute index => .native (layout.computeCarryGates wide constant index)
  | .extract index => .native (layout.extractCarryGates index)
  | .vent index _ => .vent (layout.carryHelper index.val) ⟨index.val - 1, by omega⟩
  | .finish index => .native (layout.finishCarryGates wide constant index)

/-- Each native arm is fixed; the vent is the original real measurement/reset instruction. -/
def atomCode (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) : Atom width →
      Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false
  | .compute index => computeCode layout wide physical sameWires source index
  | .extract index => .unitary (native physical sameWires (layout.extractCarryGates index))
  | .vent index positive => Instruction.circuit physical sameWires output
      (selectedInstruction layout wide 0 (.vent index positive))
  | .finish index => finishCode layout wide physical sameWires source index

/-- Literal chronological composition of the fixed source-position instructions. -/
def wordCode (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) : List (Atom width) →
      Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false
  | [] => .id _
  | atom :: rest => (atomCode layout wide physical sameWires source output atom).seq
      (wordCode layout wide physical sameWires source output rest)

/-- Compute before extracting and venting the preceding carry, then finish the next carry. -/
def stepWord (index : Fin (width - 1)) : List (Atom width) :=
  [.compute index, .extract index] ++
    (if positive : 0 < index.val then [.vent index positive] else []) ++ [.finish index]

/-- Increasing source positions reuse exactly the original alternating physical helpers. -/
def word (width : Nat) : List (Atom width) := (List.ofFn stepWord).flatten

/-- The actual offset prefix precedes every actual carry and retained physical outcome. -/
def code (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  (offsetCode layout physical sameWires source).seq
    (wordCode layout wide physical sameWires source output (word width))

/-- The semantic instruction listing is exactly the original static carry stage. -/
lemma stepWord_selected (layout : Layout encoding width) (wide : 2 ≤ width)
    (constant : BitVec width) (index : Fin (width - 1)) :
    (stepWord index).map (selectedInstruction layout wide constant) =
      layout.streamingStep wide constant index := by
  unfold stepWord Layout.streamingStep
  split <;> simp only [List.map_append, List.map_cons, List.map_nil, selectedInstruction]

/-- All source-position instructions have the original static chronological listing. -/
lemma word_selected (layout : Layout encoding width) (wide : 2 ≤ width)
    (constant : BitVec width) :
    (word width).map (selectedInstruction layout wide constant) =
      (List.ofFn (layout.streamingStep wide constant)).flatten := by
  simp only [word, List.map_flatten, List.map_ofFn, Function.comp_def, stepWord_selected]

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Streaming
