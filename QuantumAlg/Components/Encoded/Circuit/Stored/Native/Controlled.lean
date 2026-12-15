/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Resources
import all QuantumAlg.Components.Encoded.BitGates.Controlled.ExternalWord

/-! # Coherent external native control with two actual extra wires and dirty-work costs -/

namespace QuantumAlg.EncodedBit.StoredNative

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {Data : Type} (encoding : BinaryLabelEncoding Data) {n : Nat}

/-- Actual external lowering preserves source-word concatenation in the original order. -/
lemma external_gates_append (first second : List (GateSpec encoding)) :
    ExternalWord.gates encoding (first ++ second) =
      ExternalWord.gates encoding first ++ ExternalWord.gates encoding second := by
  induction first with
  | nil => rfl
  | cons gate rest ih =>
      let head : List (GateSpec (ExternalWord.encoding encoding)) :=
        GateSpec.withDirtyControl (ExternalWord.controlBit encoding)
          (ExternalWord.workBit encoding) (GateSpec.prodLeft ExternalWord.flags gate)
          (ExternalWord.control_disjoint encoding (gate :: rest) _ (by
            exact List.mem_map.mpr ⟨gate, List.mem_cons_self, rfl⟩))
          (ExternalWord.work_disjoint encoding (gate :: rest) _ (by
            exact List.mem_map.mpr ⟨gate, List.mem_cons_self, rfl⟩))
          (ExternalWord.control_work encoding)
      change head ++ ExternalWord.gates encoding (rest ++ second) =
        (head ++ ExternalWord.gates encoding rest) ++ ExternalWord.gates encoding second
      rw [List.append_assoc, ih]

/-- Lower each already fixed chunk once, preserving its structural source selector. -/
def controlledChunks (chunks : List (Chunk encoding n)) :
    List (Chunk (ExternalWord.encoding encoding) n) :=
  chunks.map fun chunk => ⟨chunk.selector, ExternalWord.gates encoding chunk.gates⟩

variable {ctx : RuntimeCtx .quantum} (inputs : Fin n → CInputRef ctx .bit)

private lemma selected_controlled (chunk : Chunk encoding n) (store : Store ctx) :
    selected inputs
      (⟨chunk.selector, ExternalWord.gates encoding chunk.gates⟩ :
        Chunk (ExternalWord.encoding encoding) n) store =
      ExternalWord.gates encoding (selected inputs chunk store) := by
  cases chunk with
  | mk selector gates =>
      cases selector with
      | none => rfl
      | some index =>
          change (if (store.read (inputs index)).toBool then
            ExternalWord.gates encoding gates else []) =
              ExternalWord.gates encoding
                (if (store.read (inputs index)).toBool then gates else [])
          cases (store.read (inputs index)).toBool <;> rfl

/-- Source-selected emitted words equal the literal native external lowering of the full word. -/
lemma word_controlled (chunks : List (Chunk encoding n)) (store : Store ctx) :
    word inputs (controlledChunks encoding chunks) store =
      ExternalWord.gates encoding (word inputs chunks store) := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
      change selected inputs
          (⟨chunk.selector, ExternalWord.gates encoding chunk.gates⟩ :
            Chunk (ExternalWord.encoding encoding) n) store ++
          word inputs (controlledChunks encoding rest) store =
        ExternalWord.gates encoding
          (selected inputs chunk store ++ word inputs rest store)
      rw [selected_controlled, external_gates_append, ih]

/-- Reverse only after the actual four-gate lowering and every selected chunk have been expanded. -/
lemma word_controlled_reverse (chunks : List (Chunk encoding n)) (store : Store ctx) :
    word inputs (reverseChunks (controlledChunks encoding chunks)) store =
      (ExternalWord.gates encoding (word inputs chunks store)).reverse := by
  rw [word_reverse, word_controlled]

/-- The exact two appended physical wires are part of the actual ambient register width. -/
lemma controlled_physical_width :
    (ExternalWord.encoding encoding).width = encoding.width + 2 := rfl

/-- Native quantum control is coherent and restores even a true dirty-work suffix. -/
lemma controlled_dirty_true (body : List (GateSpec encoding)) (source : Data) (active : Bool) :
    GateSpec.stepList (ExternalWord.gates encoding body) (source, (active, true)) =
      (if active then GateSpec.stepList body source else source, (active, true)) := by
  rw [ExternalWord.gates_step]
  rfl

/-- The native control witness covers every source/control/work amplitude, without measurement. -/
lemma controlled_realizes (body : List (GateSpec encoding))
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (ExternalWord.encoding encoding)
      (ExternalWord.program encoding body) environment (ExternalWord.step encoding body) :=
  ExternalWord.program_realizes encoding body environment

/-- Copy counts do not depend on native quantum control or on the stored modulus value. -/
lemma controlled_optionalCount (chunks : List (Chunk encoding n)) :
    optionalCount (controlledChunks encoding chunks) = optionalCount chunks := by
  simp only [optionalCount, controlledChunks, List.filter_map, List.length_map,
    Function.comp_def]

variable {services : ClassicalOracleModel}
  (physical : QubitLayout (ExternalWord.encoding encoding).width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (scratch : CWriteRef ctx .bit)

/-- Actual paid execution is coherent beside arbitrary reference and every old History. -/
lemma controlled_code_execute (chunks : List (Chunk encoding n))
    (separate : ∀ index, scratch.key ∉ (inputs index).storageKeys)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (code physical sameWires inputs scratch (controlledChunks encoding chunks)).execute
      environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((StoredWordInput.nativeAt physical sameWires
          (ExternalWord.gates encoding (word inputs chunks entry.1))).matrix
            environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
              let result := record (services := services) physical sameWires inputs scratch
                (controlledChunks encoding chunks) entry.1
              (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  have actual := code_execute physical sameWires inputs scratch
    (controlledChunks encoding chunks) environment Reference state
  simp_rw [operator_matrix physical sameWires inputs scratch _ _ separate,
    word_controlled] at actual
  exact actual

/-- Every real control-source copy and both clears per optional slot remain charged. -/
lemma controlled_code_classical_weight (chunks : List (Chunk encoding n))
    (path : (code (services := services) physical sameWires inputs scratch
      (controlledChunks encoding chunks)).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code physical sameWires inputs scratch (controlledChunks encoding chunks)).resourcePool
        path) = 3 * optionalCount chunks := by
  rw [code_classical_weight, controlled_optionalCount]

/-- Native lowering explicitly pays four actual Toffolis per source Toffoli. -/
lemma controlled_native_toffoli (body : List (GateSpec encoding)) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (ExternalWord.program encoding body).eventCost =
        (body.map GateSpec.cnotMultiplicity).sum +
          4 * (body.map GateSpec.toffoliMultiplicity).sum :=
  ExternalWord.program_toffoli_count encoding body

/-- Actual selected native duration includes each emitted four-gate dirty-work word. -/
lemma controlled_native_quantumTime (body : List (GateSpec encoding)) :
    (ExternalWord.program encoding body).evaluatedEventDepth Resource.Event.quantumDuration =
      (body.map GateSpec.xMultiplicity).sum + (body.map GateSpec.cnotMultiplicity).sum +
        4 * (body.map GateSpec.toffoliMultiplicity).sum :=
  ExternalWord.program_quantumTime encoding body

end

end QuantumAlg.EncodedBit.StoredNative
