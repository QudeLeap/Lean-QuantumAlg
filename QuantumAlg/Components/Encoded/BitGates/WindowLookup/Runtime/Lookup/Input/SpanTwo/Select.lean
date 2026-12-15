/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Select
import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Execution.Time

/-! # Structural selection of a bounded prefix of active target positions -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

open Execution

noncomputable section

/-- Each internal node is one structural read. Its two child subtrees are fully stored. -/
inductive ActivePrefixTree (width : Nat) where
  | leaf (initial : List (Fin width))
  | test (index : Fin width) (whenSet whenClear : ActivePrefixTree width)

namespace ActivePrefixTree

variable {width : Nat}

/-- Scan in the original order, stopping once the required active positions are known. -/
def scan : List (Fin width) → Nat → List (Fin width) → ActivePrefixTree width
  | [], _, initial => .leaf initial
  | _ :: _, 0, initial => .leaf initial
  | index :: later, fuel + 1, initial =>
      .test index (scan later fuel (initial ++ [index])) (scan later (fuel + 1) initial)

/-- Read the label of the leaf actually chosen by the input. -/
def selected (active : Fin width → Bool) : ActivePrefixTree width → List (Fin width)
  | .leaf initial => initial
  | .test index yes no => if active index then selected active yes else selected active no

lemma selected_scan (active : Fin width → Bool) (positions : List (Fin width))
    (fuel : Nat) (initial : List (Fin width)) :
    (scan positions fuel initial).selected active =
      initial ++ (positions.filter active).take fuel := by
  induction positions generalizing fuel initial with
  | nil => simp [scan, selected]
  | cons index later ih =>
    cases fuel with
    | zero => simp [scan, selected]
    | succ fuel =>
      cases read : active index
      · simp [scan, selected, read, ih]
      · simp [scan, selected, read, ih, List.append_assoc]

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
  (flags : Fin width → CInputRef ctx .bit)
  (arm : List (Fin width) → UnitaryCircuit gates oracles ctx.quantumLayout)

local notation "Model" => ExecutionModel.quantum gates oracles operations services

/-- Only the outer context reads the original key. Each selected arm is a native unitary. -/
def code : ActivePrefixTree width → Circuit Model ctx ctx false
  | .leaf initial => .unitary (arm initial)
  | .test index yes no => .ifBit (flags index) (code yes) (code no)

def record : (tree : ActivePrefixTree width) → Store ctx →
    Store ctx × (tree.code (operations := operations) (services := services) flags arm).Path
  | .leaf _, store => (store, ())
  | .test index yes no, store => by
    let yesCode : Circuit Model ctx ctx false := code flags arm yes
    let noCode : Circuit Model ctx ctx false := code flags arm no
    change Store ctx × (Circuit.ifBit (flags index) yesCode noCode).Path
    exact Circuit.ifBitStoreRecord (flags index) yesCode noCode (record yes) (record no) store

lemma record_store (tree : ActivePrefixTree width) (store : Store ctx) :
    (tree.record (operations := operations) (services := services) flags arm store).1 = store := by
  induction tree with
  | leaf => rfl
  | test index yes no ihYes ihNo =>
    let yesCode : Circuit Model ctx ctx false := yes.code flags arm
    let noCode : Circuit Model ctx ctx false := no.code flags arm
    change (Circuit.ifBitStoreRecord (flags index) yesCode noCode
      (yes.record flags arm) (no.record flags arm) store).1 = store
    rw [Circuit.ifBitStoreRecord_store, ihYes, ihNo, ite_self]

lemma execute_record (tree : ActivePrefixTree width) (environment : (Model).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (tree.code flags arm) (tree.record flags arm)
      (fun store => (arm (tree.selected (fun index => (store.read (flags index)).toBool))).matrix
        environment.quantum) environment Reference state := by
  induction tree generalizing Reference History with
  | leaf initial =>
    unfold Circuit.ExecutesStoreUnitaryRecord
    refine (Circuit.execute_unitary (allowAllocation := false)
      environment state (arm initial)).trans ?_
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  | test index yes no ihYes ihNo =>
    let yesOperator (store : Store ctx) :=
      (arm (yes.selected fun bit => (store.read (flags bit)).toBool)).matrix environment.quantum
    let noOperator (store : Store ctx) :=
      (arm (no.selected fun bit => (store.read (flags bit)).toBool)).matrix environment.quantum
    have operator_eq :
        (fun store : Store ctx => (arm ((ActivePrefixTree.test index yes no).selected
          fun bit => (store.read (flags bit)).toBool)).matrix environment.quantum) =
        (fun store : Store ctx => if (store.read (flags index)).toBool
          then yesOperator store else noOperator store) := by
      funext store
      by_cases enabled : (store.read (flags index)).toBool = true
      · simp only [selected, ite_eq_left enabled, yesOperator]
      · simp only [selected, ite_eq_right enabled, noOperator]
    rw [operator_eq]
    have result := Circuit.execute_ifBitStoreUnitaryRecord (yes.code flags arm) (no.code flags arm)
      (flags index) (yes.record flags arm) (no.record flags arm) yesOperator noOperator
      environment (fun reference {_} _ input => ihYes reference input)
      (fun reference {_} _ input => ihNo reference input) Reference state
    simpa only [code, record, id_eq] using result

lemma eventTrace_record (tree : ActivePrefixTree width) (store : Store ctx) :
    (tree.code (operations := operations) (services := services) flags arm).eventTrace
      (tree.record flags arm store).2 =
      (arm (tree.selected fun index => (store.read (flags index)).toBool)).eventTrace
        operations services := by
  induction tree with
  | leaf => rfl
  | test index yes no ihYes ihNo =>
    simp only [record, code, selected, Circuit.ifBitStoreRecord]
    split <;> rename_i enabled
    · simpa [enabled, Circuit.eventTrace] using ihYes
    · simpa [enabled, Circuit.eventTrace] using ihNo

lemma eventDepth_record (tree : ActivePrefixTree width) (store : Store ctx) :
    (tree.code (operations := operations) (services := services) flags arm).eventDepth
      (tree.record flags arm store).2 =
      (arm (tree.selected fun index => (store.read (flags index)).toBool)).eventDepth
        operations services := by
  induction tree with
  | leaf => rfl
  | test index yes no ihYes ihNo =>
    simp only [record, code, selected, Circuit.ifBitStoreRecord]
    split <;> rename_i enabled
    · simpa [enabled, Circuit.eventDepth] using ihYes
    · simpa [enabled, Circuit.eventDepth] using ihNo

lemma quantumTime_le (tree : ActivePrefixTree width) (limit : Nat)
    (bounded : ∀ initial, (Circuit.unitary (operations := operations)
      (classicalOracles := services) (allowAllocation := false)
      (arm initial)).quantumTime () ≤ limit)
    (path : (tree.code (operations := operations) (services := services) flags arm).Path) :
    (tree.code flags arm).quantumTime path ≤ limit := by
  induction tree with
  | leaf initial =>
    cases path
    exact bounded initial
  | test _ _ _ ihYes ihNo =>
    cases path with
    | inl side => exact ihYes side
    | inr side => exact ihNo side

/-- The budget counts both stored subtrees and one node for each structural test. -/
def storedSize (leafSize : Nat) : Nat → Nat → Nat
  | 0, _ => leafSize
  | _ + 1, 0 => leafSize
  | left + 1, fuel + 1 => 1 + storedSize leafSize left fuel + storedSize leafSize left (fuel + 1)

lemma scan_size_le (leafSize : Nat)
    (bound : ∀ initial, (Circuit.unitary (operations := operations) (classicalOracles := services)
      (allowAllocation := false) (arm initial)).size ≤ leafSize)
    (positions : List (Fin width)) (fuel : Nat) (initial : List (Fin width)) :
    ((scan positions fuel initial).code (operations := operations) (services := services)
      flags arm).size ≤ storedSize leafSize positions.length fuel := by
  induction positions generalizing fuel initial with
  | nil => exact bound initial
  | cons index later ih =>
    cases fuel with
    | zero => exact bound initial
    | succ fuel =>
      exact Nat.add_le_add
        (Nat.add_le_add_left (ih fuel (initial ++ [index])) 1) (ih (fuel + 1) initial)

end ActivePrefixTree

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
