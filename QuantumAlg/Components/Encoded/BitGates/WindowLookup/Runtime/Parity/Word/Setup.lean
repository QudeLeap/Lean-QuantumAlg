/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Workspace
import all QuantumAlg.Components.Classical.Word.PowerOfTwo

/-! # Prepare the measured mask and reusable divisors in actual native code -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word.Workspace

open Execution ClassicalWorkspace ClassicalRoutines.TerminalDecode ClassicalRoutines.Word
open ClassicalAlgorithms.TerminalDecode

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {extra : Nat} {inner : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (cells : Cells inner (shapes extra))

def seed : List (Fin (passes extra)) → Circuit (Model .empty services) inner inner
  | [] => .id (model := Model .empty services) inner
  | i :: rest => (PowerOfTwo.into (model := Model .empty services)
        (Registers.distance i) (slot cells (address i))).seq (seed rest)

def seedRecord : (indices : List (Fin (passes extra))) → Store inner →
    Store inner × (seed (services := services) cells indices).Path
  | [], store => (store, ())
  | i :: rest, store =>
      let start := PowerOfTwo.step (model := Model .empty services) (Registers.distance i)
        (slot cells (address i)) store
      let finish := seedRecord rest start.1
      (finish.1, (start.2, finish.2))

lemma seed_execute (indices : List (Fin (passes extra)))
    (environment : (Model .empty services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State inner Reference (services.HiddenState × History)) :
    (seed (services := services) cells indices).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := seedRecord (services := services) cells indices entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  induction indices generalizing Reference History with
  | nil =>
    exact (Circuit.execute_id_mapClassical (allowAllocation := true)
      environment Reference state).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  | cons i rest ih =>
    exact Circuit.execute_sequenceStoreRecord
      (PowerOfTwo.into (model := Model .empty services)
        (Registers.distance i) (slot cells (address i))) (seed cells rest)
      environment (PowerOfTwo.step (model := Model .empty services)
        (Registers.distance i) (slot cells (address i)))
      (seedRecord cells rest)
      (PowerOfTwo.into_execute (model := Model .empty services)
        (Registers.distance i) (slot cells (address i))) ih
      Reference state

variable (measured : CInputRef inner (.bits (extra + 3)))

def bits : List (CInputRef inner .bit) :=
  List.ofFn (fun i => CInputRef.bitsGet measured (sourceIndex .littleEndian i))

def setup : Circuit (Model .empty services) inner inner :=
  (into (model := Model .empty services) .littleEndian measured (slot cells (maskSlot extra))).seq
      (seed cells (List.finRange (passes extra)))

def setupRecord : Store inner →
    Store inner × (setup (services := services) cells measured).Path :=
  Circuit.sequenceStoreRecord
    (into (model := Model .empty services) .littleEndian measured (slot cells (maskSlot extra)))
      (seed cells (List.finRange (passes extra)))
    (foldStep (model := Model .empty services) (slot cells (maskSlot extra))
      (bits measured))
      (seedRecord cells (List.finRange (passes extra)))

lemma setup_execute (environment : (Model .empty services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State inner Reference (services.HiddenState × History)) :
    (setup (services := services) cells measured).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := setupRecord (services := services) cells measured entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) :=
  Circuit.execute_sequenceStoreRecord
    (into (model := Model .empty services) .littleEndian measured (slot cells (maskSlot extra)))
      (seed cells (List.finRange (passes extra)))
    environment (foldStep (model := Model .empty services) (slot cells (maskSlot extra))
      (bits measured))
      (seedRecord cells (List.finRange (passes extra)))
    (terminalDecode_fold_execute (model := Model .empty services) (slot cells (maskSlot extra))
      (bits measured))
    (seed_execute cells (List.finRange (passes extra)) environment) Reference state

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word.Workspace
