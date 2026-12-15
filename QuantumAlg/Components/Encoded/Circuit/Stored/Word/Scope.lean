/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Resources
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Semantics
import all QuantumAlg.Core.Execution.Classical.Workspace.Record
import all QuantumAlg.Core.Execution.Store.Ext

/-!
# One real classical scope around a paid load, native body and paid unload

The sole stored-word implementation is used at both boundaries. Its scratch
is actually allocated by the lexical instruction and removed only after the
second charged cleanup. Every original Store cell is preserved. The native
body is fixed syntax and no stored value constructs either child program.
-/

namespace QuantumAlg.EncodedBit.StoredWordScope

noncomputable section

open QuantumAlg Execution GateSpec BinaryLabelEncoding

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {n : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : EncodedBit.Word encoding n) (input : CInputRef ctx (.unsignedWord n))
  (key : StorageKey) (fresh : key ∉ ctx.keys)

abbrev workCtx := ctx.addWorkspace key .bit fresh

def scratch : CWriteRef (workCtx key fresh) .bit := CWriteRef.workspaceHead ctx key .bit fresh

def source : CInputRef (workCtx key fresh) (.unsignedWord n) :=
  input.underWorkspace key .bit fresh

include sameWires in
lemma scoped_wires : physical.toQuantum.wires = (workCtx key fresh).quantumLayout.wires :=
  sameWires

lemma source_separate : (scratch key fresh).key ∉ (source input key fresh).storageKeys := by
  change key ∉ (input.underWorkspace key .bit fresh).storageKeys
  rw [CInputRef.storageKeys_underWorkspace]
  exact fun present => fresh (input.storageKeys_subset_context present)

/-- Both calls use the same actual freshly allocated classical cell. -/
def load : Circuit (StoredWordInput.model services) (workCtx key fresh) (workCtx key fresh) :=
  StoredWordInput.code physical (scoped_wires physical sameWires key fresh) target
    (source input key fresh) (scratch key fresh)

/-- The native body is supplied before execution as one literal finite primitive list. -/
def native (gates : List (GateSpec encoding)) :
    UnitaryCircuit AlgorithmGate.model .empty (workCtx key fresh).quantumLayout :=
  StoredWordInput.nativeAt physical (scoped_wires physical sameWires key fresh) gates

/-- A supplied complete Circuit is fixed before any source Store or runtime value is read. -/
def hybridBody
    (program : Circuit (StoredWordInput.model services) (workCtx key fresh) (workCtx key fresh)) :
    Circuit (StoredWordInput.model services) (workCtx key fresh) (workCtx key fresh) :=
  .seq (load physical sameWires target input key fresh)
    (.seq program (load physical sameWires target input key fresh))

/-- Actual lexical storage surrounds the same fixed hybrid body and both charged loaders. -/
def hybridCode
    (program : Circuit (StoredWordInput.model services) (workCtx key fresh) (workCtx key fresh)) :
    Circuit (StoredWordInput.model services) ctx ctx :=
  Circuit.workspace (model := StoredWordInput.model services) ctx key .bit fresh
    (hybridBody physical sameWires target input key fresh program)

def tail (gates : List (GateSpec encoding)) :
    Circuit (StoredWordInput.model services) (workCtx key fresh) (workCtx key fresh) :=
  .seq (.unitary (native physical sameWires key fresh gates))
    (load physical sameWires target input key fresh)

def body (gates : List (GateSpec encoding)) :
    Circuit (StoredWordInput.model services) (workCtx key fresh) (workCtx key fresh) :=
  hybridBody physical sameWires target input key fresh
    (.unitary (native physical sameWires key fresh gates))

/-- A real scratch push/pop encloses both paid loader executions and the same native body. -/
def code (gates : List (GateSpec encoding)) : Circuit (StoredWordInput.model services) ctx ctx :=
  hybridCode physical sameWires target input key fresh
    (.unitary (native physical sameWires key fresh gates))

/-- Actual chronological loader record, not an independent implementation transition. -/
def loadRecord (store : Store (workCtx key fresh)) :
    Store (workCtx key fresh) × (load (services := services) physical sameWires target
      input key fresh).Path :=
  StoredWordInput.record physical (scoped_wires physical sameWires key fresh) target
    (source input key fresh) (scratch key fresh) store

/-- The real native child changes no Store value and contributes its unit path. -/
def tailRecord (gates : List (GateSpec encoding)) (store : Store (workCtx key fresh)) :
    Store (workCtx key fresh) × (tail (services := services) physical sameWires target
      input key fresh gates).Path :=
  let last := loadRecord physical sameWires target input key fresh store
  (last.1, ((), last.2))

def bodyRecord (gates : List (GateSpec encoding)) (store : Store (workCtx key fresh)) :
    Store (workCtx key fresh) × (body (services := services) physical sameWires target
      input key fresh gates).Path :=
  let first := loadRecord physical sameWires target input key fresh store
  let last := tailRecord physical sameWires target input key fresh gates first.1
  (last.1, (first.2, last.2))

lemma loadRecord_other (store : Store (workCtx key fresh)) {shape : CShape}
    (observed : CInputRef ctx shape) :
    (loadRecord (services := services) physical sameWires target input key fresh store).1.read
      (observed.underWorkspace key .bit fresh) =
        store.read (observed.underWorkspace key .bit fresh) := by
  apply StoredWordInput.record_other
  change key ∉ (observed.underWorkspace key .bit fresh).storageKeys
  rw [CInputRef.storageKeys_underWorkspace]
  exact fun present => fresh (observed.storageKeys_subset_context present)

/-- Every original structural read survives both actual paid loader executions. -/
lemma bodyRecord_other (gates : List (GateSpec encoding)) (store : Store (workCtx key fresh))
    {shape : CShape} (observed : CInputRef ctx shape) :
    (bodyRecord (services := services) physical sameWires target input key fresh gates
      store).1.read (observed.underWorkspace key .bit fresh) =
        store.read (observed.underWorkspace key .bit fresh) := by
  unfold bodyRecord tailRecord
  rw [loadRecord_other, loadRecord_other]

/-- The real lexical cell returns zero before it is removed; no dirty restoration is asserted. -/
lemma bodyRecord_scratch_zero (gates : List (GateSpec encoding))
    (store : Store (workCtx key fresh)) :
    ((bodyRecord (services := services) physical sameWires target input key fresh gates
      store).1.read (.storage (scratch key fresh).toCStorageRef)).toBool = false :=
  StoredWordInput.record_scratch_zero physical (scoped_wires physical sameWires key fresh)
    target (source input key fresh) (scratch key fresh) _

/-- The actual pop restores the entire incoming Store, including arbitrary unused cells. -/
lemma bodyRecord_pop (gates : List (GateSpec encoding)) (store : Store ctx) :
    Store.popWorkspace key .bit fresh
      (bodyRecord (services := services) physical sameWires target input key fresh gates
        (store.pushWorkspace key .bit fresh)).1 = store := by
  apply Store.store_eq_of_storage_reads
  intro shape observed
  rw [Store.read_popWorkspace_underWorkspace, bodyRecord_other,
    Store.read_pushWorkspace_underWorkspace]

end

end QuantumAlg.EncodedBit.StoredWordScope
