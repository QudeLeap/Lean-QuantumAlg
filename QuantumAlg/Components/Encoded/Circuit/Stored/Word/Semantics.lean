/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Word
import all QuantumAlg.Util.Nat.FixedWidth

/-!
# The charged stored-word program really loads the original source word

Only this proof interpretation resolves stored X/identity arms into a gate
list. Actual Circuit constructors never call it. Source support separation
preserves every original structural Store read; the scratch itself is owned
mutable storage and is explicitly returned zero, rather than arbitrary dirty.
-/

namespace QuantumAlg.EncodedBit.StoredWordInput

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec BinaryLabelEncoding

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {n : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : EncodedBit.Word encoding n)
  (input : CInputRef ctx (.unsignedWord n)) (scratch : CWriteRef ctx .bit)

lemma copiedStore_other (position : Fin n) (store : Store ctx) {shape : CShape}
    (observed : CInputRef ctx shape) (separate : scratch.key ∉ observed.storageKeys) :
    (copiedStore input scratch position store).read observed = store.read observed :=
  Store.read_applyOp_of_not_mem_storageKeys store (readOp input scratch position) observed separate

lemma clearedStore_other (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (separate : scratch.key ∉ observed.storageKeys) :
    (clearedStore scratch store).read observed = store.read observed :=
  Store.read_applyOp_of_not_mem_storageKeys store (clearOp scratch) observed separate

/-- Every original structural read survives all actual paid copies. -/
lemma loadRecord_other (positions : List (Fin n)) (store : Store ctx) {shape : CShape}
    (observed : CInputRef ctx shape) (separate : scratch.key ∉ observed.storageKeys) :
    (loadRecord (services := services) physical sameWires target input scratch positions
      store).1.read observed = store.read observed := by
  induction positions generalizing store with
  | nil => rfl
  | cons position rest ih =>
      change (loadRecord (services := services) physical sameWires target input scratch rest
        (copiedStore input scratch position store)).1.read observed = _
      rw [ih, copiedStore_other input scratch position store observed separate]

/-- Initialization, all copies and final cleanup preserve every actual original Store cell. -/
lemma record_other (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (separate : scratch.key ∉ observed.storageKeys) :
    (record (services := services) physical sameWires target input scratch store).1.read
        observed =
      store.read observed := by
  unfold record
  rw [clearStep_other, loadRecord_other, clearStep_other]
  all_goals exact separate

/-- The closed classical source ref is MSB-indexed; the target word is numerical LSB-indexed. -/
lemma input_lsb (store : Store ctx) (position : Fin n) :
    (store.read (.wordBitGet input position.rev)).toBool =
      (store.read input).toNat.testBit position.val := by
  change ((store.read input).wordBitGet position.rev).toBool = _
  cases stored : store.read input with
  | unsignedWord value =>
      change value.val.testBit (n - 1 - position.rev.val) = value.val.testBit position.val
      congr 1
      simp only [Fin.rev]
      omega

/-- The actual source value occurs only in this mathematical interpretation. -/
def storedWord (store : Store ctx) : Fin (2 ^ n) :=
  ⟨(store.read input).toNat, CShape.Value.toNat_lt (store.read input)⟩

lemma storedWord_copied (position : Fin n) (store : Store ctx)
    (separate : scratch.key ∉ input.storageKeys) :
    storedWord input (copiedStore input scratch position store) = storedWord input store := by
  apply Fin.ext
  change ((copiedStore input scratch position store).read input).toNat = _
  rw [copiedStore_other input scratch position store input separate]
  rfl

lemma storedWord_cleared (store : Store ctx) (separate : scratch.key ∉ input.storageKeys) :
    storedWord input (clearedStore scratch store) = storedWord input store := by
  apply Fin.ext
  change ((clearedStore scratch store).read input).toNat = _
  rw [clearedStore_other scratch store input separate]
  rfl

/-- Proof-only resolution of the fixed public position schedule. -/
def loadGateList (constant : Fin (2 ^ n)) : List (Fin n) → List (GateSpec encoding)
  | [] => []
  | position :: rest =>
      (if constant.val.testBit position.val then [.x (target.bit position)] else []) ++
        loadGateList constant rest

private lemma nativeAt_append_matrix (first second : List (GateSpec encoding))
    (environment : OracleModel.empty.Interpretation) :
    (nativeAt physical sameWires (first ++ second)).matrix environment =
      (nativeAt physical sameWires second).matrix environment *
        (nativeAt physical sameWires first).matrix environment := by
  have listLaw : (programList physical .empty (first ++ second)).matrix environment =
      (programList physical .empty second).matrix environment *
        (programList physical .empty first).matrix environment := by
    induction first with
    | nil => simp only [List.nil_append, programList, UnitaryCircuit.identity_matrix, mul_one]
    | cons gate rest ih =>
        simp only [List.cons_append, programList, UnitaryCircuit.seq_matrix]
        rw [ih, mul_assoc]
  simp only [nativeAt, unitaryOfEqualWires_matrix, listLaw,
    UnitaryOperator.unitaryOperator_reindex_mul]

/-- The actual per-Store operator has the original source value and exact physical X schedule. -/
lemma selectedLoad_matrix (positions : List (Fin n)) (store : Store ctx)
    (separate : scratch.key ∉ input.storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    (selectedLoad physical sameWires target input scratch store positions).matrix environment =
      (nativeAt physical sameWires
        (loadGateList target (storedWord input store) positions)).matrix environment := by
  induction positions generalizing store with
  | nil => rfl
  | cons position rest ih =>
      simp only [selectedLoad, UnitaryCircuit.seq_matrix]
      rw [ih, storedWord_copied input scratch position store separate]
      rw [loadGateList, nativeAt_append_matrix]
      have bitAgree : ((copiedStore input scratch position store).read
          (.storage scratch.toCStorageRef)).toBool =
          (storedWord input store).val.testBit position.val := by
        have actual := readStep_scratch (services := .empty) input scratch position store
        exact actual.trans (input_lsb input store position)
      rw [bitSelected, bitAgree]
      cases chosen : (storedWord input store).val.testBit position.val <;> rfl

lemma selected_matrix (store : Store ctx) (separate : scratch.key ∉ input.storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    (selected physical sameWires target input scratch store).matrix environment =
      (nativeAt physical sameWires
        (loadGateList target (storedWord input store) (List.finRange n))).matrix environment := by
  rw [selected, selectedLoad_matrix physical sameWires target input scratch _ _ separate,
    storedWord_cleared input scratch store separate]

/-- Full CQ execution is linked to the original source word, not a self-description of the code. -/
lemma code_execute_original (separate : scratch.key ∉ input.storageKeys)
    (environment : (model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (code physical sameWires target input scratch).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((nativeAt physical sameWires (loadGateList target (storedWord input entry.1)
          (List.finRange n))).matrix environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let result := record physical sameWires target input scratch entry.1
          (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  rw [code_execute]
  simp_rw [selected_matrix physical sameWires target input scratch _ separate environment.quantum]

lemma loadGateList_filter (constant : Fin (2 ^ n)) (positions : List (Fin n)) :
    loadGateList target constant positions =
      (positions.filter (fun index => constant.val.testBit index.val)).map
        (fun index => GateSpec.x (target.bit index)) := by
  induction positions with
  | nil => rfl
  | cons index rest ih =>
      cases chosen : constant.val.testBit index.val <;>
        simp only [loadGateList, chosen, Bool.false_eq_true, ↓reduceIte,
          List.filter_cons, List.map_cons, List.nil_append, List.cons_append, ih]

lemma full_loadGateList (constant : Fin (2 ^ n)) :
    loadGateList target constant (List.finRange n) =
      EncodedBit.Word.xorConstantGates target constant := by
  simp only [loadGateList_filter, EncodedBit.Word.xorConstantGates,
    EncodedBit.Word.constantOneIndices]
  rw [show (List.ofFn (fun index : Fin n => index)) = List.finRange n from List.ofFn_id n]

/-- Actual loading xors exactly the original numerical source bits into the declared word. -/
lemma full_load_get (constant : Fin (2 ^ n)) (index : Fin n)
    (distinct : Function.Injective (fun i => (target.bit i).wire)) (state : Data) :
    (target.bit index).get
        (stepList (loadGateList target constant (List.finRange n)) state) =
      ((target.bit index).get state ^^ constant.val.testBit index.val) := by
  rw [full_loadGateList]
  exact EncodedBit.Word.xorConstantStep_get_target target constant index
    (fun other different same => different (distinct same)) state

end

end QuantumAlg.EncodedBit.StoredWordInput
