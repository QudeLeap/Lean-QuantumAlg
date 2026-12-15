/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Code

/-!
# Complete chronological CQ records for actual paid native Fold phases

These operators interpret the already fixed physical code. Every native
consumer receives the actual Store after its two paid mutations; its real
copy/clear outputs precede two fresh restore outputs. No Store constructs
instructions, and no classical history is reversed.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldCode

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution EncodedBit GateSpec ClassicalRoutines.CounterDispatch

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (scratch : CWriteRef ctx .bit)

/-- Exact actual source-copy, branch and two-clear records on the fully lowered native word. -/
def nativeRecord (backwards : Bool)
    (source : CInputRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) :
    Store ctx × (nativeCode (services := services) role within sameWires scratch
      backwards source body).Path :=
  StoredNative.record (allowAllocation := false) (services := services)
    (QubitLayout.canonical _) sameWires (FoldHalf.inputs source) scratch
    (nativeChunks role within backwards body) store

/-- Mathematical interpretation of that actual fixed paid native execution. -/
def nativeOperator (backwards : Bool)
    (source : CInputRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) (environment : OracleModel.empty.Interpretation) :
    UnitaryOperator ctx.register :=
  StoredNative.operator (allowAllocation := false) (services := services)
    (QubitLayout.canonical _) sameWires (FoldHalf.inputs source) scratch
    (nativeChunks role within backwards body) store environment

/-- All old Store/Hidden/History/Reference correlations and all native path outputs remain exact. -/
lemma native_execute (backwards : Bool)
    (source : CInputRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (nativeCode role within sameWires scratch backwards source body).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (nativeOperator (services := services) role within sameWires scratch backwards source body
          entry.1 environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let actual := nativeRecord (services := services)
              role within sameWires scratch backwards source body entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  StoredNative.code_execute (allowAllocation := false) (QubitLayout.canonical _) sameWires
    (FoldHalf.inputs source) scratch _ environment Reference state

/-- All real structural reads disjoint from scratch survive either complete native direction. -/
lemma nativeRecord_read (backwards : Bool)
    (source : CInputRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (separate : scratch.key ∉ observed.storageKeys) :
    (nativeRecord (services := services) role within sameWires scratch
      backwards source body store).1.read observed = store.read observed :=
  StoredNative.record_other (allowAllocation := false) (QubitLayout.canonical _) sameWires
    (FoldHalf.inputs source) scratch _ store observed separate

/-- Keep both mutations, the complete native path and both fresh restore outputs in order. -/
def negativeRecord (backwards : Bool) (slot : CWriteRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) :
    Store ctx × (Constants.Negative.aroundCode (model := StoredBits.model services) slot
      (nativeCode (services := services) role within sameWires scratch
        backwards (readWord slot) body)).Path :=
  let first := Constants.Negative.negateStep (model := StoredBits.model services) slot store false
  let middle := nativeRecord (services := services)
    role within sameWires scratch backwards (readWord slot) body first.1
  let last := Constants.Negative.restoreStep (model := StoredBits.model services)
    slot middle.1 false
  (last.1, (first.2, (middle.2, last.2)))

/-- The actual native operator is evaluated only after the real two paid classical mutations. -/
def negativeOperator (backwards : Bool) (slot : CWriteRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) (environment : OracleModel.empty.Interpretation) :
    UnitaryOperator ctx.register :=
  nativeOperator (services := services) role within sameWires scratch backwards (readWord slot) body
    (Constants.Negative.negateStep (model := StoredBits.model services) slot store false).1
    environment

/-- Both paid mutation pairs and the actual fully placed native phase retain original p and
every other structural read separated from the real constant slot and scratch. -/
lemma negativeRecord_frame (backwards : Bool)
    (slot : CWriteRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (slotSeparate : slot.key ∉ observed.storageKeys)
    (scratchSeparate : scratch.key ∉ observed.storageKeys) :
    (negativeRecord (services := services) role within sameWires scratch
      backwards slot body store).1.read observed = store.read observed := by
  let negative : Store ctx :=
    (Constants.Negative.negateStep (model := StoredBits.model services) slot store false).1
  let native : Store ctx :=
    (nativeRecord (services := services)
      role within sameWires scratch backwards (readWord slot) body negative).1
  change ((Constants.Negative.restoreStep (model := StoredBits.model services)
    slot native false).1).read observed = store.read observed
  rw [Constants.Negative.restore_frame (model := StoredBits.model services)
    slot native observed slotSeparate false]
  change (nativeRecord (services := services) role within sameWires scratch
    backwards (readWord slot) body negative).1.read observed = store.read observed
  rw [nativeRecord_read (services := services) role within sameWires scratch
    backwards (readWord slot) body negative observed scratchSeparate]
  exact Constants.Negative.negate_frame (model := StoredBits.model services)
    slot store observed slotSeparate false

/-- A real supplied positive cell is restored after the actual complete native phase.
Only the genuine scratch separation is needed to derive its intermediate negative read. -/
lemma negativeRecord_restores (backwards : Bool)
    (slot : CWriteRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) (positive : 0 < (store.read (readWord slot)).toNat)
    (different : scratch.key ≠ slot.key) :
    ((negativeRecord (services := services) role within sameWires scratch
      backwards slot body store).1.read (readWord slot)).toNat =
        (store.read (readWord slot)).toNat := by
  let negative : Store ctx :=
    (Constants.Negative.negateStep (model := StoredBits.model services) slot store false).1
  let native : Store ctx :=
    (nativeRecord (services := services)
      role within sameWires scratch backwards (readWord slot) body negative).1
  change ((Constants.Negative.restoreStep (model := StoredBits.model services)
    slot native false).1.read (readWord slot)).toNat = (store.read (readWord slot)).toNat
  have actual : (native.read (readWord slot)).toNat =
      2 ^ ((w + 1) + 3) - (store.read (readWord slot)).toNat := by
    dsimp only [native]
    rw [nativeRecord_read (services := services)
      role within sameWires scratch backwards (readWord slot) body
      negative (readWord slot)
      (by simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using different)]
    exact Constants.Negative.negate_value (model := StoredBits.model services)
      slot store positive false
  exact Constants.Negative.restore_value (model := StoredBits.model services)
    slot native (store.read (readWord slot)).toNat positive
    (store.read (readWord slot)).toNat_lt actual false

/-- The complete full-bank half perimeter restores the half value produced by the four actual
preparation operations, for either fresh native direction and either original caller role. -/
lemma halfRecord_prepared_value (backwards : Bool) (refs : Constants.Refs ctx (w + 1))
    (separate : Constants.Separate refs) (different : scratch.key ≠ refs.half.key)
    (store : Store ctx) :
    let prepared := (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    ((negativeRecord (services := services) role within sameWires scratch backwards refs.half
      (halfBody within) prepared).1.read (readWord refs.half)).toNat =
        (store.read refs.input).toNat / 2 + 1 := by
  let prepared : Store ctx :=
    (Constants.prepareStep (model := StoredBits.model services) refs store false).1
  have value : (prepared.read (readWord refs.half)).toNat =
      (store.read refs.input).toNat / 2 + 1 :=
    (Constants.prepare_values (model := StoredBits.model services) refs separate store false).2
  have positive : 0 < (prepared.read (readWord refs.half)).toNat := by rw [value]; omega
  exact (negativeRecord_restores (services := services) role within sameWires scratch
    backwards refs.half (halfBody within) prepared positive different).trans value

/-- The actual full-bank reflected plus perimeter restores p+1 from paid original-p preparation,
without inserting a free constant label or a native preservation premise. -/
lemma plusRecord_prepared_value (backwards : Bool) (refs : Constants.Refs ctx (w + 1))
    (separate : Constants.Separate refs) (different : scratch.key ≠ refs.plus.key)
    (store : Store ctx) :
    let prepared := (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    ((negativeRecord (services := services) role within sameWires scratch backwards refs.plus
      (reflectionBody within) prepared).1.read (readWord refs.plus)).toNat =
        (store.read refs.input).toNat + 1 := by
  let prepared : Store ctx :=
    (Constants.prepareStep (model := StoredBits.model services) refs store false).1
  have value : (prepared.read (readWord refs.plus)).toNat =
      (store.read refs.input).toNat + 1 :=
    (Constants.prepare_values (model := StoredBits.model services) refs separate store false).1
  have positive : 0 < (prepared.read (readWord refs.plus)).toNat := by rw [value]; omega
  exact (negativeRecord_restores (services := services) role within sameWires scratch
    backwards refs.plus (reflectionBody within) prepared positive different).trans value

/-- Complete subnormalized CQ execution of the actual paid perimeter retains every old and new
record and uses the genuine intermediate Store for native source reads. -/
lemma negative_execute (backwards : Bool) (slot : CWriteRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (Constants.Negative.aroundCode (model := StoredBits.model services) slot
      (nativeCode role within sameWires scratch backwards (readWord slot) body)).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (negativeOperator (services := services) role within sameWires scratch backwards slot body
          entry.1 environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let actual := negativeRecord (services := services)
              role within sameWires scratch backwards slot body entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  rw [Constants.Negative.around_execute, native_execute,
    ExecutionState.applyUnitary_mapClassical]
  simp only [State.mapHistory, ExecutionState.executionState_mapClassical_comp,
    Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end Inversion.Runtime.FoldCode

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
