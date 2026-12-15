/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Scope.Owned
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Scope.Scratch
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Placement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Layout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Workspace
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits
import all QuantumAlg.Components.Classical.CounterDispatch.Native
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Support
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Classical
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Workspace
import all QuantumAlg.Core.Execution.Classical.Workspace.Record
import all QuantumAlg.Core.Execution.Classical.Composition.Record
import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Execution.State

/-!
# The original bank operator inside the actual complete scratch lifetime

Actual scratch entry encloses the already owned constant-cell consumer. Its
returned Store feeds the real final clear and pop. The record family is fixed
before runtime values or states, and every path, service state and Reference
is preserved. Original modulus support is the only runtime input condition.
Its same returned-Store family preserves the full source read through the pop.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole.Scope.Scratch

noncomputable section

open Execution EncodedBit ClassicalRoutines.CounterDispatch

variable {outer : RuntimeCtx .quantum} {services : ClassicalOracleModel} {w : Nat}

/-- Append the actual scratch clear and pop to the complete owned consumer record. -/
def closedRecord (role : FoldPlacement.Role) (backwards : Bool)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      outer.quantumLayout.wires)
    (source : CInputRef outer (.unsignedWord (w + 1)))
    (ownedRecord : Store (context outer) → Store (context outer) ×
      (consumer (services := services) role backwards sameWires source).Path) :
    Store outer → Store outer ×
      (code (services := services) role backwards sameWires source).Path :=
  Circuit.workspaceStoreRecord outer.canonicalFreshKey .bit outer.canonicalFreshKey_fresh
    (body (services := services) role backwards sameWires source)
    (Circuit.sequenceStoreRecord
      (consumer (services := services) role backwards sameWires source)
      (cleanup (services := services) (outer := outer)) ownedRecord
      (Native.step (model := StoredBits.model services) (allowAllocation := true)
        (clearBitOp (head outer))))

private lemma close_supported_record (role : FoldPlacement.Role) (backwards : Bool)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      outer.quantumLayout.wires)
    (source : CInputRef outer (.unsignedWord (w + 1)))
    (ownedRecord : Store (context outer) → Store (context outer) ×
      (consumer (services := services) role backwards sameWires source).Path)
    (value : Nat) (expected : UnitaryOperator outer.register)
    (environment : (StoredBits.model services).Environment)
    (actual : Circuit.HasStoreUnitaryRecordOn
      (fun store => (store.read (input source)).toNat = value)
      (consumer (services := services) role backwards sameWires source)
      ownedRecord (fun _ => expected) environment) :
    Circuit.HasStoreUnitaryRecordOn (fun store => (store.read source).toNat = value)
      (code (services := services) role backwards sameWires source)
      (closedRecord role backwards sameWires source ownedRecord) (fun _ => expected)
      environment := by
  let cleanupRecord := Native.step (model := StoredBits.model services) (allowAllocation := true)
    (clearBitOp (head outer))
  have cleared : Circuit.HasStoreUnitaryRecordOn (fun _ => True)
      (cleanup (services := services) (outer := outer)) cleanupRecord (fun _ => 1)
      environment := by
    apply Circuit.HasStoreUnitaryRecordOn.of_classical
    intro Reference History historyFinite state
    exact (Native.leaf_execute (model := StoredBits.model services) (allowAllocation := true)
      (clearBitOp (head outer)) environment Reference state).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
  have completed := Circuit.HasStoreUnitaryRecordOn.seq
    (consumer (services := services) role backwards sameWires source)
    (cleanup (services := services) (outer := outer)) ownedRecord cleanupRecord
    (fun _ => expected) (fun _ => 1) environment
    (fun store => (store.read (input source)).toNat = value) (fun _ => True)
    actual cleared (fun _ _ => True.intro)
  have same := completed.congr_operator (fun _ _ => one_mul expected)
  exact Circuit.HasStoreUnitaryRecordOn.workspace outer.canonicalFreshKey .bit
    outer.canonicalFreshKey_fresh (body (services := services) role backwards sameWires source)
    _ (fun _ => expected) environment (fun store => (store.read source).toNat = value)
    (fun store => (store.read (input source)).toNat = value) same (fun store fixed =>
      (congrArg CShape.Value.toNat (Store.read_pushWorkspace_underWorkspace store
        outer.canonicalFreshKey .bit outer.canonicalFreshKey_fresh source)).trans fixed)

/-- The genuine clear and pop preserve the full source read returned by the actual consumer. -/
lemma closedRecord_input (role : FoldPlacement.Role) (backwards : Bool)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      outer.quantumLayout.wires)
    (source : CInputRef outer (.unsignedWord (w + 1)))
    (ownedRecord : Store (context outer) → Store (context outer) ×
      (consumer (services := services) role backwards sameWires source).Path)
    (store : Store outer)
    (preserved :
      (ownedRecord (store.pushWorkspace outer.canonicalFreshKey .bit
        outer.canonicalFreshKey_fresh)).1.read (input source) = store.read source) :
    (closedRecord role backwards sameWires source ownedRecord store).1.read source =
      store.read source := by
  let before := ownedRecord (store.pushWorkspace outer.canonicalFreshKey .bit
    outer.canonicalFreshKey_fresh)
  let after := Native.step (model := StoredBits.model services) (allowAllocation := true)
    (clearBitOp (head outer)) before.1
  have popped := Store.read_popWorkspace_underWorkspace outer.canonicalFreshKey .bit
    outer.canonicalFreshKey_fresh after.1 source
  have cleared := scratch_cleanup_old_read (services := services) before.1 source
  exact popped.trans (cleared.trans preserved)

/-- Scratch ownership preserves the arbitrary runtime bank contract and the complete input read. -/
lemma code_bank_records
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      outer.quantumLayout.wires)
    (source : CInputRef outer (.unsignedWord (w + 1))) :
    ∃ records : (role : FoldPlacement.Role) → (backwards : Bool) → Store outer →
        Store outer × (code (services := services) role backwards sameWires source).Path,
      (∀ role backwards store,
        (records role backwards store).1.read source = store.read source) ∧
      ∀ (role : FoldPlacement.Role) (backwards : Bool)
        (value : Fin (2 ^ (w + 1))) (nontrivial : 1 < value.val)
        (environment : (StoredBits.model services).Environment),
        Circuit.HasStoreUnitaryRecordOn (fun store => (store.read source).toNat = value.val)
          (code (services := services) role backwards sameWires source) (records role backwards)
          (fun _ => bankExpected sameWires role backwards value nontrivial environment.quantum)
          environment := by
  have separate : (head outer).key ∉ (input source).storageKeys := by
    change outer.canonicalFreshKey ∉
      (source.underWorkspace outer.canonicalFreshKey .bit
        outer.canonicalFreshKey_fresh).storageKeys
    rw [CInputRef.storageKeys_underWorkspace]
    exact fun present => outer.canonicalFreshKey_fresh
      (CInputRef.storageKeys_subset_context source present)
  obtain ⟨ownedRecords, retained, correct⟩ := withConstants_bank_records (services := services)
    (sameWires.trans (scratch_context_quantumWires outer).symm) (input source) (head outer) separate
  refine ⟨fun role backwards => closedRecord role backwards sameWires source
    (ownedRecords role backwards), ?_, ?_⟩
  · intro role backwards store
    have inside := retained role backwards
      (store.pushWorkspace outer.canonicalFreshKey .bit outer.canonicalFreshKey_fresh)
    have entered := Store.read_pushWorkspace_underWorkspace store
      outer.canonicalFreshKey .bit outer.canonicalFreshKey_fresh source
    exact closedRecord_input role backwards sameWires source
      (ownedRecords role backwards) store (inside.trans entered)
  intro role backwards value nontrivial environment
  exact close_supported_record role backwards sameWires source (ownedRecords role backwards)
    value.val (bankExpected sameWires role backwards value nontrivial environment.quantum)
    environment (correct role backwards value nontrivial environment)

end

end Inversion.Runtime.Whole.Scope.Scratch

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
