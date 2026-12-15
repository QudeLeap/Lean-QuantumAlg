/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Constants.Scope.Composition
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Constants.Scope
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Constants
import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Support
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Workspace
import all QuantumAlg.Core.Execution.Classical.Workspace.Record
import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Algorithm.ExecutionState.Map

/-!
# Closing the actual prepared record inside its two owned constant cells

The supplied prefix is the already executed preparation followed by the fixed
consumer. Its actual returned Store feeds both real clears. The record retains
the original right-associated path, followed by the two genuine workspace pops.
This is a mathematical record of the existing code, not another execution.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Constants.Scope

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution EncodedBit

variable {services : ClassicalOracleModel} {caller : RuntimeCtx .quantum} {capacity : Nat}

/-- Append the two real clears, preserving the code's original preparation-consumer path. -/
def completedPreparedRecord (input : CInputRef caller (.unsignedWord capacity))
    (program : Circuit (StoredBits.model services)
      (context caller capacity) (context caller capacity))
    (preparedRecord : Store (context caller capacity) → Store (context caller capacity) ×
      ((Constants.prepare (model := StoredBits.model services) (refs input)).seq program).Path)
    (store : Store (context caller capacity)) :
    Store (context caller capacity) × (body input program).Path :=
  let before := preparedRecord store
  let cleared := Constants.cleanupStep (model := StoredBits.model services)
    (refs input) before.1 true
  (cleared.1, (before.2.1, (before.2.2, cleared.2)))

/-- The same two actual workspace records surround the completed preparation-consumer record. -/
def ownedPreparedRecord (input : CInputRef caller (.unsignedWord capacity))
    (program : Circuit (StoredBits.model services)
      (context caller capacity) (context caller capacity))
    (preparedRecord : Store (context caller capacity) → Store (context caller capacity) ×
      ((Constants.prepare (model := StoredBits.model services) (refs input)).seq program).Path) :
    Store caller → Store caller × (code input program).Path :=
  Circuit.workspaceStoreRecord (model := StoredBits.model services) (ctx := caller)
    (plusKey caller) (.unsignedWord (capacity + 3))
    caller.canonicalFreshKey_fresh
    (Circuit.workspace (model := StoredBits.model services)
      (plusCtx caller capacity) (halfKey caller capacity)
      (.unsignedWord (capacity + 3)) (plusCtx caller capacity).canonicalFreshKey_fresh
        (body input program))
    (Circuit.workspaceStoreRecord (model := StoredBits.model services)
      (ctx := plusCtx caller capacity) (halfKey caller capacity) (.unsignedWord (capacity + 3))
      (plusCtx caller capacity).canonicalFreshKey_fresh (body input program)
        (completedPreparedRecord input program preparedRecord))

/-- Actual cleanup only extends the full classical record of the supported prefix. -/
lemma body_hasStoreUnitaryRecordOn (input : CInputRef caller (.unsignedWord capacity))
    (program : Circuit (StoredBits.model services)
      (context caller capacity) (context caller capacity))
    (preparedRecord : Store (context caller capacity) → Store (context caller capacity) ×
      ((Constants.prepare (model := StoredBits.model services) (refs input)).seq program).Path)
    (allowed : Store (context caller capacity) → Prop)
    (expected : UnitaryOperator caller.register)
    (environment : (StoredBits.model services).Environment)
    (actual : Circuit.HasStoreUnitaryRecordOn allowed
      ((Constants.prepare (model := StoredBits.model services) (refs input)).seq program)
      preparedRecord (fun _ => expected) environment) :
    Circuit.HasStoreUnitaryRecordOn allowed (body input program)
      (completedPreparedRecord input program preparedRecord) (fun _ => expected) environment := by
  intro Reference History historyFinite state supported
  have prefixEquation := actual Reference state supported
  unfold Circuit.ExecutesStoreUnitaryRecord at prefixEquation ⊢
  rw [body_execute_prepared, prefixEquation]
  erw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Support enters through the genuine double push and the same record leaves by both real pops. -/
lemma code_hasStoreUnitaryRecordOn (input : CInputRef caller (.unsignedWord capacity))
    (program : Circuit (StoredBits.model services)
      (context caller capacity) (context caller capacity))
    (preparedRecord : Store (context caller capacity) → Store (context caller capacity) ×
      ((Constants.prepare (model := StoredBits.model services) (refs input)).seq program).Path)
    (allowed : Store caller → Prop) (inside : Store (context caller capacity) → Prop)
    (expected : UnitaryOperator caller.register)
    (environment : (StoredBits.model services).Environment)
    (actual : Circuit.HasStoreUnitaryRecordOn inside
      ((Constants.prepare (model := StoredBits.model services) (refs input)).seq program)
      preparedRecord (fun _ => expected) environment)
    (enters : ∀ store, allowed store → inside (pushed (capacity := capacity) store)) :
    Circuit.HasStoreUnitaryRecordOn allowed (code input program)
      (ownedPreparedRecord input program preparedRecord) (fun _ => expected) environment := by
  have completed := body_hasStoreUnitaryRecordOn input program preparedRecord inside
    expected environment actual
  let middle := fun store : Store (plusCtx caller capacity) => inside
    (store.pushWorkspace (halfKey caller capacity) (.unsignedWord (capacity + 3))
      (plusCtx caller capacity).canonicalFreshKey_fresh)
  have half := Circuit.HasStoreUnitaryRecordOn.workspace (halfKey caller capacity)
    (.unsignedWord (capacity + 3)) (plusCtx caller capacity).canonicalFreshKey_fresh
    (body input program) (completedPreparedRecord input program preparedRecord)
    (fun _ => expected) environment middle inside completed (fun _ proper => proper)
  exact Circuit.HasStoreUnitaryRecordOn.workspace (plusKey caller)
    (.unsignedWord (capacity + 3)) caller.canonicalFreshKey_fresh _ _
    (fun _ => expected) environment allowed middle half enters

/-- Cleanup and both pops preserve every full source read retained by the actual prefix. -/
lemma ownedPreparedRecord_input (input : CInputRef caller (.unsignedWord capacity))
    (program : Circuit (StoredBits.model services)
      (context caller capacity) (context caller capacity))
    (preparedRecord : Store (context caller capacity) → Store (context caller capacity) ×
      ((Constants.prepare (model := StoredBits.model services) (refs input)).seq program).Path)
    (store : Store caller)
    (preserved : (preparedRecord (pushed store)).1.read (refs input).input =
      (pushed store).read (refs input).input) :
    (ownedPreparedRecord input program preparedRecord store).1.read input = store.read input := by
  let after := Constants.cleanupStep (model := StoredBits.model services)
    (refs input) (preparedRecord (pushed store)).1 true
  have outerRead := Store.read_popWorkspace_underWorkspace (plusKey caller)
    (.unsignedWord (capacity + 3)) caller.canonicalFreshKey_fresh
    (Store.popWorkspace (halfKey caller capacity) (.unsignedWord (capacity + 3))
      (plusCtx caller capacity).canonicalFreshKey_fresh after.1) input
  have innerRead := Store.read_popWorkspace_underWorkspace (halfKey caller capacity)
    (.unsignedWord (capacity + 3)) (plusCtx caller capacity).canonicalFreshKey_fresh after.1
    (input.underWorkspace (plusKey caller) (.unsignedWord (capacity + 3))
      caller.canonicalFreshKey_fresh)
  have cleared := Constants.cleanup_input (model := StoredBits.model services)
    (refs input) (refs_separate input) (preparedRecord (pushed store)).1 true
  exact outerRead.trans (innerRead.trans
    (cleared.trans (preserved.trans (source_read input store))))

end

end Inversion.Runtime.Constants.Scope

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
