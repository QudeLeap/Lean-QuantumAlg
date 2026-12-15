/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Controlled
import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Placement
import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Load.Mask
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Load.Selection

/-!
# Paid original-modulus reads before a fixed original EEA native stage

Each original modulus bit is copied into the supplied actual scratch and
cleared at both boundaries, even when its stored native arm is empty. The
native arms depend only on the selected width and old point capacity. The
main loader keeps the three intrinsic tail positions for outer preparation.
The reverse is a new paid schedule in reversed native order.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Runtime

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open QuantumAlg EncodedBit GateSpec BinaryLabelEncoding Execution
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open StoredNative.PhysicalPlacement ControlledResidentWidthPlacement

/-- Each original Work1 numeric position stores its fixed native arm and structural p selector. -/
def sourceLoadChunk {width capacity : Nat} (within : width ≤ capacity)
    (index : Fin (width + 3)) : StoredNative.Chunk (SharedEEA.encoding width) capacity :=
  loadChunkWithArm within index [.x (firstWordBit width index.rev)]

/-- Every intrinsic p bit is genuinely read, including the three empty native tail arms. -/
def sourceLoadChunks {width capacity : Nat} (within : width ≤ capacity) :
    List (StoredNative.Chunk (SharedEEA.encoding width) capacity) :=
  (List.ofFn fun index : Fin (width + 3) => index).map (sourceLoadChunk within)

/-- Each already fixed intrinsic chunk receives the complete actual point-bank placement. -/
def bankChunks {w width : Nat} (within : width ≤ w + 1)
    (chunks : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1))) :
    List (StoredNative.Chunk (RuntimeBank.prefixEncoding w) (w + 1)) :=
  chunks.map fun chunk => ⟨chunk.selector, bankWord within chunk.gates⟩

/-- Main modulus load followed by the original m-only current-divisor-length native stage. -/
def forwardChunks {w width : Nat} (within : width ≤ w + 1) :
    List (StoredNative.Chunk (RuntimeBank.prefixEncoding w) (w + 1)) :=
  bankChunks within (sourceLoadChunks within ++ [⟨none, InitialLengthWrite.gates width⟩])

/-- Reverse only the fully lowered native instructions; each optional slot pays new reads/clears. -/
def backwardChunks {w width : Nat} (within : width ≤ w + 1) :=
  StoredNative.reverseChunks (forwardChunks within)

private lemma filter_map_as_flatMap {Source Target : Type} (items : List Source)
    (predicate : Source → Bool) (value : Source → Target) :
    (items.filter predicate).map value =
      items.flatMap (fun item => if predicate item then [value item] else []) := by
  induction items with
  | nil => rfl
  | cons head rest ih =>
      cases selected : predicate head <;> simp [selected, ih]

/-- The real source-selected native word is exactly the original static main mask's word. -/
lemma sourceLoad_word (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    {ctx : RuntimeCtx .quantum} (inputs : Fin capacity → CInputRef ctx .bit)
    (store : Store ctx)
    (reads : ∀ index, (store.read (inputs index)).toBool = modulus.testBit index.val) :
    StoredNative.word inputs (sourceLoadChunks within) store =
      Work1Constant.gates modulus.size (BitVec.equivFin (InitialPortProgram.mask modulus)) := by
  change _ =
    ((List.ofFn fun bit : Fin (modulus.size + 3) => bit).filter fun bit =>
      (InitialPortProgram.mask modulus).getLsbD bit.val).map
        (fun bit => GateSpec.x (firstWordBit modulus.size bit.rev))
  rw [filter_map_as_flatMap]
  simp only [StoredNative.word, sourceLoadChunks, List.flatMap_map]
  apply List.flatMap_congr
  intro index _present
  rw [LoadMask.mainMask_source_bit]
  exact selected_load_arm within index (.x (firstWordBit modulus.size index.rev))
    inputs store modulus.testBit reads

lemma bankWord_nil {w width : Nat} (within : width ≤ w + 1) :
    bankWord within [] = [] := rfl

private lemma selected_append (width : Nat)
    (first second : List (GateSpec (SharedEEA.encoding width))) :
    ControlledSourceWord.selectedGates width (first ++ second) =
      ControlledSourceWord.selectedGates width first ++
        ControlledSourceWord.selectedGates width second := by
  change ExternalWord.gates (Scanned.encoding width)
      ((first ++ second).map (GateSpec.prodLeft (poolEncoding width))) =
    ExternalWord.gates (Scanned.encoding width)
        (first.map (GateSpec.prodLeft (poolEncoding width))) ++
      ExternalWord.gates (Scanned.encoding width)
        (second.map (GateSpec.prodLeft (poolEncoding width)))
  erw [List.map_append, StoredNative.external_gates_append]

private lemma normalWord_append (width : Nat)
    (first second : List (GateSpec (SharedEEA.encoding width))) :
    Runtime.normalWord width (first ++ second) =
      Runtime.normalWord width first ++ Runtime.normalWord width second :=
  stored_native_mapped_append_of
    (fun items : List (GateSpec (SharedEEA.encoding width)) =>
      ((ControlledSourceWord.selectedGates width items).map
        (GateSpec.prodLeft (ControlledResidentFrame.savedEncoding width))).map
          (ControlledResidentFrame.layout width).placeGate)
    (ControlledResidentNormal.layout width).placeGate
    (stored_native_mapped_append_of
      (fun items : List (GateSpec (SharedEEA.encoding width)) =>
        (ControlledSourceWord.selectedGates width items).map
          (GateSpec.prodLeft (ControlledResidentFrame.savedEncoding width)))
      (ControlledResidentFrame.layout width).placeGate
      (stored_native_mapped_append_of (ControlledSourceWord.selectedGates width)
        (GateSpec.prodLeft (ControlledResidentFrame.savedEncoding width))
        (selected_append width))) first second

private lemma capacityWord_append {width capacity : Nat} (within : width ≤ capacity)
    (first second : List (GateSpec (SharedEEA.encoding width))) :
    capacityWord within (first ++ second) =
      capacityWord within first ++ capacityWord within second :=
  stored_native_mapped_append_of
    (fun items : List (GateSpec (SharedEEA.encoding width)) =>
      (normalWord width items).map
        (GateSpec.prodLeft (finIdentity (subsystem within).complementWidth)))
    (full within).placeGate
    (stored_native_mapped_append_of (normalWord width)
      (GateSpec.prodLeft (finIdentity (subsystem within).complementWidth))
      (normalWord_append width)) first second


lemma bankWord_append {w width : Nat} (within : width ≤ w + 1)
    (first second : List (GateSpec (SharedEEA.encoding width))) :
    bankWord within (first ++ second) = bankWord within first ++ bankWord within second :=
  stored_native_mapped_append_of
    (fun items : List (GateSpec (SharedEEA.encoding width)) =>
      (capacityWord within items).map (GateSpec.prodLeft (RuntimeBank.suffixEncoding w)))
    (GateSpec.prodRight (RuntimeWorkspace.encoding w))
    (stored_native_mapped_append_of (capacityWord within)
      (GateSpec.prodLeft (RuntimeBank.suffixEncoding w))
      (capacityWord_append within)) first second

/-- Paid source selection commutes with the same static physical native placement. -/
lemma word_bankChunks {w width : Nat} (within : width ≤ w + 1)
    {ctx : RuntimeCtx .quantum} (inputs : Fin (w + 1) → CInputRef ctx .bit)
    (chunks : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1)))
    (store : Store ctx) :
    StoredNative.word inputs (bankChunks within chunks) store =
      bankWord within (StoredNative.word inputs chunks store) := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
      simp only [bankChunks, List.map_cons, StoredNative.word, List.flatMap_cons] at ih ⊢
      rw [ih, bankWord_append]
      congr 1
      cases selector : chunk.selector with
      | none => simp only [StoredNative.selected, selector]
      | some index =>
          simp only [StoredNative.selected, selector]
          cases (store.read (inputs index)).toBool <;> rfl

lemma bankChunks_optionalCount {w width : Nat} (within : width ≤ w + 1)
    (chunks : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1))) :
    StoredNative.optionalCount (bankChunks within chunks) =
      StoredNative.optionalCount chunks := by
  simp only [StoredNative.optionalCount, bankChunks, List.filter_map, List.length_map,
    Function.comp_def]

/-- The paid forward selects exactly the original main load followed by the same m-only stage. -/
lemma forward_word_original (modulus w : Nat) (within : modulus.size ≤ w + 1)
    {ctx : RuntimeCtx .quantum} (inputs : Fin (w + 1) → CInputRef ctx .bit)
    (store : Store ctx)
    (reads : ∀ index, (store.read (inputs index)).toBool = modulus.testBit index.val) :
    StoredNative.word inputs (forwardChunks within) store =
      bankWord within
        (Work1Constant.gates modulus.size (BitVec.equivFin (InitialPortProgram.mask modulus)) ++
          InitialLengthWrite.gates modulus.size) := by
  let body := sourceLoadChunks within ++ [⟨none, InitialLengthWrite.gates modulus.size⟩]
  have expanded := StoredNative.stored_native_word_append_none_of inputs
    (sourceLoadChunks within) store _ (InitialLengthWrite.gates modulus.size)
    (sourceLoad_word modulus (w + 1) within inputs store reads)
  have placed := word_bankChunks within inputs body store
  exact placed.trans (congrArg (bankWord within) expanded)

/-- Fresh reverse reads select the literal reverse after complete native lowering and placement. -/
lemma backward_word_original (modulus w : Nat) (within : modulus.size ≤ w + 1)
    {ctx : RuntimeCtx .quantum} (inputs : Fin (w + 1) → CInputRef ctx .bit)
    (store : Store ctx)
    (reads : ∀ index, (store.read (inputs index)).toBool = modulus.testBit index.val) :
    StoredNative.word inputs (backwardChunks within) store =
      (bankWord within
        (Work1Constant.gates modulus.size (BitVec.equivFin (InitialPortProgram.mask modulus)) ++
          InitialLengthWrite.gates modulus.size)).reverse := by
  have reversed := StoredNative.word_reverse inputs (forwardChunks within) store
  have literal := forward_word_original modulus w within inputs store reads
  exact reversed.trans (congrArg (@List.reverse (GateSpec (RuntimeBank.prefixEncoding w))) literal)

private lemma optionalCount_append {Data : Type} {encoding : BinaryLabelEncoding Data}
    {count : Nat} (first second : List (StoredNative.Chunk encoding count)) :
    StoredNative.optionalCount (first ++ second) =
      StoredNative.optionalCount first + StoredNative.optionalCount second := by
  simp only [StoredNative.optionalCount, List.filter_append, List.length_append]

private lemma count_with_final_word {Data : Type} {encoding : BinaryLabelEncoding Data}
    {count : Nat} (chunks : List (StoredNative.Chunk encoding count))
    (last : List (GateSpec encoding)) :
    StoredNative.optionalCount (chunks ++ [⟨none, last⟩]) ≤ chunks.length := by
  rw [optionalCount_append]
  exact List.length_filter_le _ _

lemma forwardChunks_optionalCount_le {w width : Nat} (within : width ≤ w + 1) :
    StoredNative.optionalCount (forwardChunks within) ≤ width + 3 := by
  let chunks := sourceLoadChunks within
  let tail := InitialLengthWrite.gates width
  have count := bankChunks_optionalCount within (chunks ++ [⟨none, tail⟩])
  exact count.le.trans ((count_with_final_word chunks tail).trans_eq
    (by simp only [chunks, sourceLoadChunks, List.length_map, List.length_ofFn]))

variable {w width : Nat} (within : width ≤ w + 1)
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (input : CInputRef ctx (.unsignedWord (w + 1))) (scratch : CWriteRef ctx .bit)

/-- Structural reads name the same original p reference at every stored source position. -/
def modulusInputs (index : Fin (w + 1)) : CInputRef ctx .bit :=
  .wordBitGet input index.rev

/-- No allocation, source value, mathematical inverse or witness constructs this fixed child. -/
def forwardCode (allowAllocation : Bool := true) :
    Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  StoredNative.code (allowAllocation := allowAllocation) (QubitLayout.canonical _) sameWires
    (modulusInputs input) scratch (forwardChunks within)

/-- An actual fresh paid reverse child, rather than a dagger of classical execution. -/
def backwardCode (allowAllocation : Bool := true) :
    Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  StoredNative.code (allowAllocation := allowAllocation) (QubitLayout.canonical _) sameWires
    (modulusInputs input) scratch (backwardChunks within)

/-- The complete forward retains actual Store updates, hidden data and the full path. -/
lemma forwardCode_execute (environment : (StoredBits.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (allowAllocation : Bool := true) :
    (forwardCode (allowAllocation := allowAllocation) within sameWires input scratch).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (StoredNative.operator (allowAllocation := allowAllocation) (services := services)
          (QubitLayout.canonical _) sameWires (modulusInputs input) scratch
          (forwardChunks within) entry.1 environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let result := StoredNative.record (allowAllocation := allowAllocation)
            (services := services) (QubitLayout.canonical _) sameWires (modulusInputs input)
            scratch (forwardChunks within) entry.1
          (result.1, (entry.2.1, (entry.2.2, result.2)))) :=
  StoredNative.code_execute (allowAllocation := allowAllocation) (QubitLayout.canonical _)
    sameWires (modulusInputs input) scratch (forwardChunks within)
    environment Reference state

/-- The actual reverse likewise retains every new copy, clear and branch outcome. -/
lemma backwardCode_execute (environment : (StoredBits.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (allowAllocation : Bool := true) :
    (backwardCode (allowAllocation := allowAllocation) within sameWires input scratch).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (StoredNative.operator (allowAllocation := allowAllocation) (services := services)
          (QubitLayout.canonical _) sameWires (modulusInputs input) scratch
          (backwardChunks within) entry.1 environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let result := StoredNative.record (allowAllocation := allowAllocation)
            (services := services) (QubitLayout.canonical _) sameWires (modulusInputs input)
            scratch (backwardChunks within) entry.1
          (result.1, (entry.2.1, (entry.2.2, result.2)))) :=
  StoredNative.code_execute (allowAllocation := allowAllocation) (QubitLayout.canonical _)
    sameWires (modulusInputs input) scratch (backwardChunks within)
    environment Reference state

/-- Original p remains readable after the complete actual paid forward. -/
lemma forward_record_input (store : Store ctx) (separate : scratch.key ∉ input.storageKeys)
    (allowAllocation : Bool := true) :
    (StoredNative.record (allowAllocation := allowAllocation) (services := services)
      (QubitLayout.canonical _) sameWires (modulusInputs input) scratch
      (forwardChunks within) store).1.read input = store.read input :=
  StoredNative.record_other (allowAllocation := allowAllocation) (QubitLayout.canonical _)
    sameWires (modulusInputs input) scratch (forwardChunks within) store input separate

/-- Cleanup still uses the same original p reference after every new paid reverse read. -/
lemma backward_record_input (store : Store ctx) (separate : scratch.key ∉ input.storageKeys)
    (allowAllocation : Bool := true) :
    (StoredNative.record (allowAllocation := allowAllocation) (services := services)
      (QubitLayout.canonical _) sameWires (modulusInputs input) scratch
      (backwardChunks within) store).1.read input = store.read input :=
  StoredNative.record_other (allowAllocation := allowAllocation) (QubitLayout.canonical _)
    sameWires (modulusInputs input) scratch (backwardChunks within) store input separate

/-- Every full forward path pays all actual copied bits and both clears of each optional slot. -/
lemma forwardCode_classical_weight_le {allowAllocation : Bool}
    (path : (forwardCode (services := services) (allowAllocation := allowAllocation)
      within sameWires input scratch).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((forwardCode (allowAllocation := allowAllocation)
        within sameWires input scratch).resourcePool path) ≤ 3 * (width + 3) := by
  unfold forwardCode at path ⊢
  rw [StoredNative.code_classical_weight (allowAllocation := allowAllocation)]
  exact Nat.mul_le_mul_left 3 (forwardChunks_optionalCount_le within)

/-- Every reverse path separately pays new copies and clears, including all identity arms. -/
lemma backwardCode_classical_weight_le {allowAllocation : Bool}
    (path : (backwardCode (services := services) (allowAllocation := allowAllocation)
      within sameWires input scratch).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((backwardCode (allowAllocation := allowAllocation)
        within sameWires input scratch).resourcePool path) ≤ 3 * (width + 3) := by
  have weight := StoredNative.code_classical_weight (services := services)
    (allowAllocation := allowAllocation) (QubitLayout.canonical _) sameWires
    (modulusInputs input) scratch (backwardChunks within) path
  have count := StoredNative.optionalCount_reverse (forwardChunks within)
  exact weight.le.trans (Nat.mul_le_mul_left 3
    (count.le.trans (forwardChunks_optionalCount_le within)))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Runtime
