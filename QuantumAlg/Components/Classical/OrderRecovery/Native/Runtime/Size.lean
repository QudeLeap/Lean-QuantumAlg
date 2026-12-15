/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Construction
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Validation.Resources
import all QuantumAlg.Components.Classical.TerminalDecode.Size
import all QuantumAlg.Components.Classical.ConstantWord.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-!
# Complete stored syntax of runtime recovery

Both real Boolean arms contribute, including an untaken arm. The stored scan
body counts once independently of its execution count, even at zero fuel.
Every initializer, candidate temporary and genuine outer field scope is
included. The allowance depends only on declared dimensions, never inputs.
-/

namespace QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime

open scoped BigOperators

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {modulusWidth width phaseBits : Nat}

/-- Real division and the lexical multiply/add temporary contribute six stored nodes. -/
lemma candidate_size (numerator denominator previous older : CInputRef ctx (.unsignedWord width))
    (division : CWriteRef ctx (cursorDivisionShape width))
    (candidate : CWriteRef ctx (.unsignedWord width)) :
    (candidatePrefix (model := model) numerator denominator previous older
      division candidate).size =
      6 := by
  simp only [candidatePrefix, scopedContinuant, continuantBody, Circuit.circuit_seq_size,
    Circuit.circuit_workspace_size, BitWord.instruction, Circuit.circuit_classical_size]

/-- Both acceptance and rejection instruction trees are present before the stored bit is read. -/
lemma selection_size (cells : ScanCells ctx modulusWidth width)
    (remainder : CInputRef ctx (.unsignedWord width)) :
    (selectCandidate (model := model) cells remainder).size = 15 := by
  rw [selectCandidate, Circuit.circuit_ifBit_size]
  simp only [selectionChoice, CShape.Value.toBool, Bool.false_eq_true, ite_false, ite_true,
    advanceCursor, acceptCursor, Circuit.circuit_seq_size, BitWord.instruction,
    Circuit.circuit_classical_size]

/-- The complete visit stores its candidate prefix, runtime validation and both cursor arms. -/
lemma visit_size (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth width)
    (division : CWriteRef ctx (cursorDivisionShape width)) :
    (visitWithDivision (model := model) modulus base cells division).size = 18 * width + 38 := by
  simp only [visitWithDivision, Circuit.circuit_seq_size, candidate_size, validation_size,
    selection_size]
  omega

/-- Activity stores the complete real visit and its zero-event identity arm. -/
lemma slot_size (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth width) :
    (scanSlot (model := model) modulus base cells).size = 18 * width + 41 := by
  rw [scanSlot, Circuit.circuit_ifBit_size]
  simp only [Circuit.circuit_id_size, activeVisit, Circuit.circuit_workspace_size,
    placedVisit, visit_size]
  omega

/-- Stored finite iteration counts its real body once, including when no slot is executed. -/
lemma scan_size (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth width) (count : Nat) :
    (scan (model := model) modulus base cells count).size = 18 * width + 42 := by
  rw [scan, Circuit.circuit_iterate_size, slot_size]
  omega

private lemma initialization_size (sample : CInputRef ctx (.bits phaseBits)) :
    (initializeScan (model := model) ctx modulusWidth phaseBits sample).size =
      10 * (phaseBits + 1) + 9 := by
  simp only [initializeScan, Circuit.circuit_seq_size, decodeInitialNumerator,
    TerminalDecode.intoFromBitRefs, TerminalDecode.foldBitRefs_size, List.length_ofFn,
    ConstantWord.constantWord_size, BitWord.instruction, Circuit.circuit_classical_size]
  omega

private lemma body_size (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits)) (output : CWriteRef ctx (outputShape phaseBits)) :
    (recoveryBody (model := model) modulus base sample output).size =
      28 * (phaseBits + 1) + 54 := by
  simp only [recoveryBody, Circuit.circuit_seq_size, initialization_size, scan_size,
    BitWord.instruction, Circuit.circuit_classical_size]
  omega

omit [BitWord.Selected model] in
private lemma scope_size (ctx : RuntimeCtx model.kind) (modulusWidth width : Nat)
    (fields : List RecoveryField)
    (body : Circuit model (fieldsContext ctx modulusWidth width fields)
      (fieldsContext ctx modulusWidth width fields)) :
    (scopeRecoveryFields (model := model) ctx modulusWidth width fields body).size =
      fields.length + body.size := by
  induction fields generalizing ctx with
  | nil => simp only [scopeRecoveryFields, List.length_nil, Nat.zero_add]
  | cons field rest ih =>
      rw [scopeRecoveryFields, Circuit.circuit_workspace_size, ih, List.length_cons]
      omega

/-- Independent complete syntax allowance, including all thirteen actual field scopes. -/
public def codeSize (phaseBits : Nat) : Nat := 28 * (phaseBits + 1) + 70

/-- Borrowing the divisor eliminates three constructors from the original allowance. -/
lemma into_size_add_three (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits)) (output : CWriteRef ctx (outputShape phaseBits)) :
    (into (model := model) modulus base sample output).size + 3 = codeSize phaseBits := by
  rw [into, scope_size, body_size]
  change 13 + (28 * (phaseBits + 1) + 54) + 3 = 28 * (phaseBits + 1) + 70
  omega

/-- The complete runtime recovery syntax fits the original dimension-only node allowance. -/
lemma into_size (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits)) (output : CWriteRef ctx (outputShape phaseBits)) :
    (into (model := model) modulus base sample output).size ≤ codeSize phaseBits := by
  exact (Nat.le_add_right _ 3).trans_eq
    (into_size_add_three (model := model) modulus base sample output)

end

end QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime
