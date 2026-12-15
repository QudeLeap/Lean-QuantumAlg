/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Normalize
import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Classical
import all QuantumAlg.Core.Execution.Classical.Composition.Record

/-! # Complete native arithmetic path for the original raw generator -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity : Nat}
  (raw : CInputRef ctx (.unsignedWord width))
  (modulus : CInputRef ctx (.unsignedWord capacity))
  (scratch : CWriteRef ctx (.product (.unsignedWord width) (.unsignedWord capacity)))
  (output : CWriteRef ctx (.unsignedWord width))

/-- The actual division and narrowing record includes both native outputs. -/
def normalizeGeneratorRecord (store : Store ctx) :
    Store ctx × (normalizeGenerator (model := model) raw modulus scratch output).Path :=
  Circuit.sequenceStoreRecord (BitWord.instruction (divide raw modulus scratch))
    (BitWord.instruction (narrow scratch output))
    (BitWord.instructionStep (execution := model) (divide raw modulus scratch))
    (BitWord.instructionStep (execution := model) (narrow scratch output)) store

/-- The complete recorded Store is the one returned by the actual two native instructions. -/
lemma normalizeGeneratorRecord_store (store : Store ctx) :
    (normalizeGeneratorRecord (model := model) raw modulus scratch output store).1 =
      normalizedGeneratorStore raw modulus scratch output store := rfl

/-- Both native instructions keep every quantum-reference block and record both real outputs. -/
lemma normalizeGenerator_storeUnitaryRecord (environment : model.Environment) :
    Circuit.HasStoreUnitaryRecordOn (fun _ => True)
      (normalizeGenerator (model := model) raw modulus scratch output)
      (normalizeGeneratorRecord (model := model) raw modulus scratch output)
      (fun _ => 1) environment := by
  apply Circuit.HasStoreUnitaryRecordOn.of_classical
  intro Reference History historyFinite state
  exact Circuit.execute_sequenceStoreRecord
    (BitWord.instruction (divide raw modulus scratch))
    (BitWord.instruction (narrow scratch output)) environment
    (BitWord.instructionStep (execution := model) (divide raw modulus scratch))
    (BitWord.instructionStep (execution := model) (narrow scratch output))
    (fun _ {_} _ input => BitWord.bitWord_instruction_execute _ environment input)
    (fun _ {_} _ input => BitWord.bitWord_instruction_execute _ environment input)
    Reference state

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
