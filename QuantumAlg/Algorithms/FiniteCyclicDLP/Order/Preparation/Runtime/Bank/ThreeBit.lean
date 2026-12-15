/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Owned
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Readback
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Record
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Suffix
import all QuantumAlg.Util.Nat.FixedWidth

/-! # Both three-bit orders use the same two seven-wire native banks -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution ClassicalWorkspace Gate.ClassicalMask

noncomputable section

private def testShape (field : Fin 26) : CShape :=
  if field.val < 9 then .unsignedWord 4
  else if field.val < 11 then .unsignedWord 1
  else .bit

private def fieldKey (side : Fin 2) (field : Fin 26) : StorageKey :=
  ⟨27 * side.val + field.val⟩

private def ownedKey (side : Fin 2) : StorageKey := ⟨27 * side.val + 26⟩

private def testLayout (side : Fin 2) : QuantumLayout 7 :=
  (QubitLayout.canonical 7).toQuantum.relabel (UnitaryCircuit.binarySuffixShift (7 * side.val))

private def workEntries (side : Fin 2) : List (RuntimeEntry .quantum) :=
  List.ofFn (fun field => .storage (fieldKey side field) .workspace (testShape field))

private def bankEntries (side : Fin 2) : List (RuntimeEntry .quantum) :=
  workEntries side ++ [.ownedLayout (ownedKey side) (testLayout side)]

private lemma fixtureKeys (side : Fin 2) :
    ((bankEntries side).map RuntimeEntry.key).Nodup := by
  rw [bankEntries, List.map_append, workEntries, List.map_ofFn]
  change ((List.ofFn (fieldKey side)) ++ [ownedKey side]).Nodup
  apply List.Nodup.append
  · apply List.nodup_ofFn.mpr
    intro left right same
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg StorageKey.id same)
  · exact List.nodup_singleton _
  · apply List.disjoint_left.mpr
    intro key inWords inBank
    obtain ⟨field, fieldEq⟩ := List.mem_ofFn.mp inWords
    have keys := congrArg StorageKey.id (fieldEq.trans (List.mem_singleton.mp inBank))
    have bound := field.isLt
    change 27 * side.val + field.val = 27 * side.val + 26 at keys
    omega

private lemma fixtureWires (side : Fin 2) :
    ((bankEntries side).flatMap RuntimeEntry.quantumWires).map QuantumWire.identity =
      (testLayout side).identities := by
  have empty : (workEntries side).flatMap RuntimeEntry.quantumWires = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro wire member
    obtain ⟨entry, atEntry, present⟩ := List.mem_flatMap.mp member
    obtain ⟨field, rfl⟩ := List.mem_ofFn.mp atEntry
    exact List.not_mem_nil present
  rw [bankEntries, List.flatMap_append, empty, List.nil_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, RuntimeEntry.quantumWires,
    QuantumLayout.identities, QuantumLayout.wires, List.map_ofFn, Function.comp_def]

private def fixtureContext (side : Fin 2) : RuntimeCtx .quantum :=
  RuntimeCtx.ofEntries (bankEntries side) (fixtureKeys side)
    (by rw [fixtureWires]; exact (testLayout side).identities_nodup)

private def fixtureCell (side : Fin 2) (field : Fin 26) :
    CWriteRef (fixtureContext side) (testShape field) where
  toCStorageRef :=
    ⟨fieldKey side field, .workspace, ContextPermutation.slotOfMem
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨field, rfl⟩))⟩
  writable := by decide

private def fixtureOwned (side : Fin 2) : OwnedBank (fixtureContext side) :=
  ⟨workEntries side, [], ownedKey side, 7, testLayout side, rfl⟩

private def suffixField (index : Fin 4) : Fin 26 := ⟨3 + index.val, by omega⟩

private def bitField (start : Nat) (fits : start + 4 ≤ 26) (index : Fin 4) :
    Fin 26 := ⟨start + index.val, by omega⟩

private lemma suffixField_shape (index : Fin 4) :
    testShape (suffixField index) = .unsignedWord 4 := by
  have small : (suffixField index).val < 9 := by
    change 3 + index.val < 9
    have bound := index.isLt
    omega
  simp only [testShape, small, ↓reduceIte]

private def fixtureSuffix (side : Fin 2) (index : Fin 4) :
    CWriteRef (fixtureContext side) (.unsignedWord 4) :=
  Eq.mp (congrArg (CWriteRef (fixtureContext side)) (suffixField_shape index))
    (fixtureCell side (suffixField index))

private lemma bitField_shape (start : Nat) (fits : start + 4 ≤ 26)
    (atLeast : 11 ≤ start) (index : Fin 4) :
    testShape (bitField start fits index) = .bit := by
  have first : ¬ (bitField start fits index).val < 9 := by
    change ¬ start + index.val < 9
    omega
  have second : ¬ (bitField start fits index).val < 11 := by
    change ¬ start + index.val < 11
    omega
  simp only [testShape, first, second, ↓reduceIte]

private def fixtureFlag (side : Fin 2) (start : Nat) (fits : start + 4 ≤ 26)
    (atLeast : 11 ≤ start) (index : Fin 4) :
    CWriteRef (fixtureContext side) .bit :=
  Eq.mp (congrArg (CWriteRef (fixtureContext side))
    (bitField_shape start fits atLeast index)) (fixtureCell side (bitField start fits index))

private lemma castWrite_key {ctx : RuntimeCtx .quantum} {before after : CShape}
    (same : before = after) (ref : CWriteRef ctx before) :
    (Eq.mp (congrArg (CWriteRef ctx) same) ref).key = ref.key := by
  subst after
  rfl

private lemma fixtureSuffix_key (side : Fin 2) (index : Fin 4) :
    (fixtureSuffix side index).key = fieldKey side (suffixField index) :=
  castWrite_key (suffixField_shape index) (fixtureCell side (suffixField index))

private lemma fixtureFlag_key (side : Fin 2) (start : Nat) (fits : start + 4 ≤ 26)
    (atLeast : 11 ≤ start) (index : Fin 4) :
    (fixtureFlag side start fits atLeast index).key = fieldKey side (bitField start fits index) :=
  castWrite_key (bitField_shape start fits atLeast index) (fixtureCell side (bitField start fits
    index))

private def scratchLimit (side : Fin 2) :
    CWriteRef (fixtureContext side) (.unsignedWord 4) :=
  fixtureCell side 7

private def scratchResidue (side : Fin 2) :
    CWriteRef (fixtureContext side) (.unsignedWord 4) :=
  fixtureCell side 8

private def fixtureH (side : Fin 2) :
    Cells (fixtureContext side) (copyShapes 4) :=
  .cons ⟨fixtureCell side 18, rfl⟩ (.cons ⟨fixtureCell side 19, rfl⟩
    (.cons ⟨fixtureCell side 20, rfl⟩ (.cons ⟨fixtureCell side 21, rfl⟩ .nil)))

private lemma fixtureHDistinct (side : Fin 2) : (fixtureH side).Distinct := by
  unfold fixtureH
  simp [Cells.Distinct, Cells.AvoidsKey, fixtureCell, fieldKey]

/-- One real bank emits exactly the same byte-independent native code to read either order. -/
def threeBitBank (side : Fin 2) : Bank (fixtureContext side) 3 :=
  let owned := littleEndianOwnedTarget (width := 3) (fixtureOwned side) (by change 4 ≤ 7; decide)
    (fun _ => rfl)
  Bank.onOwned owned (fixtureCell side 0) (fixtureCell side 1) (fixtureCell side 2)
    (fixtureCell side 9) (fixtureSuffix side)
    ⟨⟨scratchLimit side, scratchResidue side, fixtureCell side 11⟩,
      fixtureCell side 12, fixtureCell side 10, fixtureCell side 13⟩
    (fixtureH side) (fixtureHDistinct side)
    (fixtureFlag side 14 (by decide) (by decide)) (fixtureFlag side 22 (by decide) (by decide))
    (by
      intro index
      rw [fixtureSuffix_key]
      have bound := index.isLt
      change (⟨27 * side.val + 9⟩ : StorageKey) ≠ ⟨27 * side.val + (3 + index.val)⟩
      intro same
      have equal := congrArg StorageKey.id same
      change 27 * side.val + 9 = 27 * side.val + (3 + index.val) at equal
      omega)

private lemma fixtureApart : (fixtureContext 0).StorageDisjoint (fixtureContext 1) := by
  apply (RuntimeCtx.storageDisjoint_iff_listDisjoint _ _).mpr
  constructor
  · apply List.disjoint_left.mpr
    intro key first second
    have bound (side : Fin 2) (member : key ∈ (fixtureContext side).keys) :
        27 * side.val ≤ key.id ∧ key.id < 27 * side.val + 27 := by
      change key ∈ ((bankEntries side).map RuntimeEntry.key) at member
      rw [bankEntries, List.map_append, workEntries, List.map_ofFn] at member
      rcases List.mem_append.mp member with paid | bank
      · have indexed : key ∈ List.ofFn (fieldKey side) := paid
        obtain ⟨i, same⟩ := List.mem_ofFn.mp indexed
        have value := congrArg StorageKey.id same
        have inside := i.isLt
        change 27 * side.val + i.val = key.id at value
        omega
      · have same : key = ownedKey side := List.mem_singleton.mp bank
        have value := congrArg StorageKey.id same
        change key.id = 27 * side.val + 26 at value
        omega
    have low := (bound 0 first).2
    have high := (bound 1 second).1
    change key.id < 27 at low
    change 27 ≤ key.id at high
    omega
  · change ((testLayout 0).identities).Disjoint ((testLayout 1).identities)
    apply List.disjoint_left.mpr
    intro port inLeft inRight
    obtain ⟨i, leftPort⟩ := List.mem_ofFn.mp inLeft
    obtain ⟨j, rightPort⟩ := List.mem_ofFn.mp inRight
    change 0 + i.val = port at leftPort
    change 7 + j.val = port at rightPort
    have below := i.isLt
    omega

private def fixtureJoin : RuntimeCtx .quantum :=
  (fixtureContext 0).disjointUnion (fixtureContext 1) fixtureApart

private def callerOrderKey : StorageKey := ⟨54⟩

private lemma callerOrderFresh : callerOrderKey ∉ fixtureJoin.keys := by decide

private def fixtureCaller : RuntimeCtx .quantum :=
  fixtureJoin.addBorrowedInput callerOrderKey (.unsignedWord 4) callerOrderFresh

private def fixtureOrderRef : CStorageRef fixtureCaller (.unsignedWord 4) :=
  CStorageRef.borrowedInputHead fixtureJoin callerOrderKey (.unsignedWord 4) callerOrderFresh

private def fixtureBorrowed : CInputRef fixtureCaller (.unsignedWord 4) :=
  .storage fixtureOrderRef

private def fixturePlacement :
    BankPlacement fixtureApart (threeBitBank 0) (threeBitBank 1) fixtureCaller :=
  BankPlacement.atEmbedding (keepFrame fixtureJoin fixtureCaller (by
    intro entry present
    exact List.mem_cons_of_mem _ present))

/-- The exact same caller program handles both positive three-bit order values. -/
def threeBitPair (oracles : OracleModel) :
    Circuit (BankModel 3 oracles) fixtureCaller fixtureCaller false :=
  twoBankPreparation fixturePlacement fixtureBorrowed

private def fixtureValues (order : Nat) (key : StorageKey) (role : StorageRole)
    (shape : CShape) (_present : RuntimeEntry.storage key role shape ∈ fixtureCaller.entries) :
    CShape.Value shape :=
  match shape with
  | .unsignedWord bits => CShape.wordOfNat bits (if key = callerOrderKey then order else 0)
  | other => CShape.initialValue other

private def fixtureStore (order : Nat) : Store fixtureCaller :=
  Store.ofValues fixtureCaller (fixtureValues order)

private lemma fixtureOrder (order : Nat) :
    ((fixtureStore order).read fixtureBorrowed).toNat = order % 16 := by
  have actual := Store.read_ofValues (fixtureValues order) fixtureOrderRef
  exact (congrArg CShape.Value.toNat actual).trans (by
    change (CShape.wordOfNat 4 (if callerOrderKey = callerOrderKey then order else 0)).toNat = _
    rw [ite_eq_left rfl]
    rfl)

private lemma fixtureSuffixDistinct (side : Fin 2) :
    Function.Injective (fun index => ((threeBitBank side).suffix index).key) := by
  intro first second same
  change (fixtureSuffix side first).key = (fixtureSuffix side second).key at same
  rw [fixtureSuffix_key, fixtureSuffix_key] at same
  have values := congrArg StorageKey.id same
  apply Fin.ext
  change 27 * side.val + (3 + first.val) = 27 * side.val + (3 + second.val) at values
  omega

/-- Both scans read the live word through one actual fixed three-bit, seven-wire code. -/
lemma threeBitPair_scans_six_seven (oracles : OracleModel) :
    let six := fixtureStore 6
    let seven := fixtureStore 7
    let sixBanks := copiedStores (oracles := oracles) fixturePlacement fixtureBorrowed six
    let sevenBanks := copiedStores (oracles := oracles) fixturePlacement fixtureBorrowed seven
    bankDenominator (oracles := oracles) (threeBitBank 0) sixBanks.1 1 = 3 ∧
      bankDenominator (oracles := oracles) (threeBitBank 1) sixBanks.2 1 = 3 ∧
      bankDenominator (oracles := oracles) (threeBitBank 0) sevenBanks.1 0 = 7 ∧
      bankDenominator (oracles := oracles) (threeBitBank 1) sevenBanks.2 0 = 7 :=
  pairedScan_six_seven (oracles := oracles) fixturePlacement fixtureBorrowed
    (fixtureSuffixDistinct 0) (fixtureSuffixDistinct 1) (by decide) (by decide)
    (fixtureStore 6) (fixtureStore 7) (fixtureOrder 6) (fixtureOrder 7)


/-- The fixed caller really executes both banks and records the original borrowed order reads. -/
lemma threeBitPair_actual (oracles : OracleModel) (environment : (BankModel 3 oracles).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State fixtureCaller Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (threeBitPair oracles)
      (twoBankPreparationRecord (oracles := oracles) fixturePlacement fixtureBorrowed
        (threeBitBank 0).record (threeBitBank 1).record)
      (twoBankPreparationOperator (oracles := oracles) fixturePlacement fixtureBorrowed
        (threeBitBank 0).record ((threeBitBank 0).operator environment.quantum)
        ((threeBitBank 1).operator environment.quantum)) environment Reference state :=
  twoBankPreparation_actual fixturePlacement fixtureBorrowed environment Reference state


end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
