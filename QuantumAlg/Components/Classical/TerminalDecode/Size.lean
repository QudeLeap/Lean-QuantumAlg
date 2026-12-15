/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.TerminalDecode.Circuit
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-!
# Static size of native terminal decoding

Each bit appends one shift and two fixed increment alternatives. The
ordered list retains one sequencing node per bit and its terminal identity.
-/

namespace QuantumAlg.ClassicalRoutines.TerminalDecode

open ClassicalAlgorithms.TerminalDecode

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- The shift, selector, increment, identity and outer sequence total five nodes. -/
lemma bitRefRoutine_size (input : CInputRef ctx .bit)
    (output : CWriteRef ctx (OutputShape width)) :
    (bitRefRoutine (model := model) input output).size = 5 := rfl

/-- The complete ordered list includes its terminal identity. -/
lemma foldBitRefs_size (output : CWriteRef ctx (OutputShape width))
    (inputs : List (CInputRef ctx .bit)) :
    (foldBitRefs (model := model) output inputs).size = 6 * inputs.length + 1 := by
  induction inputs with
  | nil => rfl
  | cons input rest ih =>
      rw [foldBitRefs, Circuit.circuit_seq_size, bitRefRoutine_size, ih]
      simp only [List.length_cons]
      omega

/-- A supplied bit string is decoded with a linear independent static-size contract. -/
lemma into_size (order : BitOrder) (input : CInputRef ctx (InputShape width))
    (output : CWriteRef ctx (OutputShape width)) :
    (into (model := model) order input output).size = 6 * width + 1 := by
  simp only [into, intoFromBitRefs, foldBitRefs_size, List.length_ofFn]

/-- The retained append schedule also stores its single allocation and outer sequence. -/
lemma terminalDecode_routine_size (ctx : RuntimeCtx model.kind) (width : Nat)
    (order : BitOrder) (input : CInputRef ctx (InputShape width))
    (key : StorageKey) (fresh : key ∉ ctx.keys) :
    (routine (model := model) ctx width order input key fresh).size = 6 * width + 3 := by
  rw [routine, Circuit.circuit_seq_size, Circuit.circuit_retain_size, into_size]
  omega

end

end QuantumAlg.ClassicalRoutines.TerminalDecode
