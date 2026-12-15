/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Core.Execution.Store.Read
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Paid reduction of an original unsigned generator to its canonical residue -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width capacity : Nat}
  (raw : CInputRef ctx (.unsignedWord width))
  (modulus : CInputRef ctx (.unsignedWord capacity))
  (scratch : CWriteRef ctx (.product (.unsignedWord width) (.unsignedWord capacity)))
  (output : CWriteRef ctx (.unsignedWord width))

private abbrev rawOperands := CInputRef.product raw modulus

private def divide : ClassicalOp (.product (.unsignedWord width) (.unsignedWord capacity))
    (.product (.unsignedWord width) (.unsignedWord capacity)) ctx ctx :=
  .divRem width capacity ctx (rawOperands raw modulus) scratch

private abbrev scratchRemainder := CInputRef.second (.storage scratch.toCStorageRef)

private def narrow : ClassicalOp (.unsignedWord capacity) (.unsignedWord width) ctx ctx :=
  .wordResize capacity width ctx (scratchRemainder scratch) output

/-- The real quotient and remainder step is followed by one actual narrowing write. -/
def normalizeGenerator {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width capacity : Nat}
    (raw : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord capacity))
    (scratch : CWriteRef ctx (.product (.unsignedWord width) (.unsignedWord capacity)))
    (output : CWriteRef ctx (.unsignedWord width)) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (divide raw modulus scratch))
    (BitWord.instruction (execution := model) (narrow scratch output))

/-- The actual classical store after both charged native arithmetic instructions. -/
def normalizedGeneratorStore (before : Store ctx) : Store ctx :=
  (before.applyOp (divide raw modulus scratch)).applyOp (narrow scratch output)

/-- The actual output holds the original unsigned value reduced by the stored modulus. -/
lemma normalizedGenerator_read (before : Store ctx)
    (positive : 0 < (before.read modulus).toNat)
    (fits : (before.read modulus).toNat ≤ 2 ^ width) :
    ((normalizedGeneratorStore raw modulus scratch output before).read
      (.storage output.toCStorageRef)).toNat =
        (before.read raw).toNat % (before.read modulus).toNat := by
  let divided := before.applyOp (divide raw modulus scratch)
  let remainder := scratchRemainder scratch
  have divRead := Store.read_applyOp_output before (divide raw modulus scratch)
  have rawValue := ClassicalOp.eval_divRem_remainder_exact width capacity ctx
    (rawOperands raw modulus) scratch (before.read (rawOperands raw modulus))
    (Nat.ne_of_gt positive)
  have stored : (divided.read remainder).toNat =
      (before.read raw).toNat % (before.read modulus).toNat :=
    (congrArg (fun value => value.second.toNat) divRead).trans rawValue
  have below : (divided.read remainder).toNat < 2 ^ width :=
    stored.trans_lt ((Nat.mod_lt _ positive).trans_le fits)
  have final := Store.read_applyOp_output divided (narrow scratch output)
  refine (congrArg CShape.Value.toNat final).trans ?_
  exact (ClassicalOp.eval_wordResize_exact capacity width ctx remainder output
    (divided.read remainder) below).trans stored

/-- The two actual writes preserve every caller reference outside their destinations. -/
lemma normalizedGenerator_keeps_read (before : Store ctx) {shape : CShape}
    (observer : CInputRef ctx shape) (scratchFree : scratch.key ∉ observer.storageKeys)
    (outputFree : output.key ∉ observer.storageKeys) :
    (normalizedGeneratorStore raw modulus scratch output before).read observer =
      before.read observer :=
  (Store.read_applyOp_of_not_mem_storageKeys _ (narrow scratch output) observer outputFree).trans
    (Store.read_applyOp_of_not_mem_storageKeys before (divide raw modulus scratch)
      observer scratchFree)

/-- The fixed syntax stores two instructions and their one chronological sequencing node. -/
lemma normalizeGenerator_size {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width capacity : Nat}
    (raw : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord capacity))
    (scratch : CWriteRef ctx (.product (.unsignedWord width) (.unsignedWord capacity)))
    (output : CWriteRef ctx (.unsignedWord width)) :
    (normalizeGenerator (model := model) raw modulus scratch output).size = 3 := rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
