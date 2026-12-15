/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Load.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Load.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Load.Restoration
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Native.Pair
import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Placement
import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Word
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Reuse

/-!
# Genuine reused placement for every paid original native stage

The complete intrinsic Normal word receives the original A/Y Reuse layout
before intrinsic-width injection. This transformation applies to whole
stored words and every fixed chunk, including loading and length writes;
it is independent of all original p reads and actual classical records.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Reuse

noncomputable section

open QuantumAlg EncodedBit GateSpec BinaryLabelEncoding Execution
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement StoredNative.PhysicalPlacement

/-- Apply the original genuine Reuse layout around the complete intrinsic normal native word. -/
def intrinsicWord (width : Nat) (body : List (GateSpec (SharedEEA.encoding width))) :
    List (GateSpec (Frame.encoding width)) :=
  (Runtime.normalWord width body).map (ControlledResidentReuse.layout width).placeGate

/-- The width injection follows the entire original Reuse layout and complete Work2 reversal. -/
def capacityWord {width capacity : Nat} (within : width ≤ capacity)
    (body : List (GateSpec (SharedEEA.encoding width))) :
    List (GateSpec (Frame.encoding capacity)) :=
  ((intrinsicWord width body).map
    (GateSpec.prodLeft (finIdentity (subsystem within).complementWidth))).map
      (full within).placeGate

/-- Every reused native stage keeps both complete runtime and original window complements. -/
def bankWord {w width : Nat} (within : width ≤ w + 1)
    (body : List (GateSpec (SharedEEA.encoding width))) :
    List (GateSpec (RuntimeBank.prefixEncoding w)) :=
  ((capacityWord within body).map (GateSpec.prodLeft (RuntimeBank.suffixEncoding w))).map
    (GateSpec.prodRight (RuntimeWorkspace.encoding w))

/-- The actual original role permutation surrounds the same complete intrinsic native action. -/
def intrinsicStep (width : Nat) (body : List (GateSpec (SharedEEA.encoding width))) :
    Frame.Raw width → Frame.Raw width :=
  (ControlledResidentReuse.layout width).step (Runtime.normalStep width body)

lemma intrinsicWord_step (width : Nat) (body : List (GateSpec (SharedEEA.encoding width)))
    (state : Frame.Raw width) :
    stepList (intrinsicWord width body) state = intrinsicStep width body state := by
  unfold intrinsicWord
  erw [FullPlacement.placeGates_step]
  unfold FullPlacement.step
  erw [Runtime.normalWord_step]
  rfl

/-- Reuse retains genuine arbitrary C/N/W; false N preserves the entire original source and Y. -/
lemma intrinsicStep_disabled (width : Nat) (body : List (GateSpec (SharedEEA.encoding width)))
    (state : Frame.Raw width) (disabled : state.2.2.1 = false) :
    intrinsicStep width body state = state := by
  have selected : ((ControlledResidentReuse.layout width).grouping state).2.2.1 = false :=
    disabled
  unfold intrinsicStep FullPlacement.step
  rw [Runtime.normalStep_disabled width body _ selected, Equiv.symm_apply_apply]

section

attribute [local irreducible] ControlledResidentWidthPlacement.full

lemma capacityWord_step {width capacity : Nat} (within : width ≤ capacity)
    (body : List (GateSpec (SharedEEA.encoding width))) (state : Frame.Raw capacity) :
    stepList (capacityWord within body) state =
      assemble within (intrinsicStep width body (source within state))
        (complement within state) := by
  have actual : stepList
      (((intrinsicWord width body).map
        (GateSpec.prodLeft (finIdentity (subsystem within).complementWidth))).map
          (full within).placeGate) state =
      (full within).grouping.symm
        (intrinsicStep width body ((full within).grouping state).1,
          ((full within).grouping state).2) :=
    @stored_native_placed_product_step (Frame.Raw width) (Complement within) (Frame.Raw capacity)
      (Frame.encoding width)
      (finIdentity (subsystem within).complementWidth) (Frame.encoding capacity)
      (full within) (intrinsicWord width body) (intrinsicStep width body)
      (intrinsicWord_step width body) state
  change @Eq (Frame.Raw capacity)
    (stepList (capacityWord within body) state)
    (assemble within (intrinsicStep width body (source within state))
      (complement within state)) at actual
  exact actual

end

lemma bankWord_step {w width : Nat} (within : width ≤ w + 1)
    (body : List (GateSpec (SharedEEA.encoding width))) (state : RuntimeBank.Prefix w) :
    stepList (bankWord within body) state =
      (state.1, (assemble within
        (intrinsicStep width body (source within state.2.1))
        (complement within state.2.1), state.2.2)) :=
  stored_native_outside_step (RuntimeWorkspace.encoding w) (Frame.encoding (w + 1))
    (RuntimeBank.suffixEncoding w) (capacityWord within body)
    (fun sourceState : Frame.Raw (w + 1) => assemble within
      (intrinsicStep width body (source within sourceState))
      (complement within sourceState))
    (capacityWord_step within body) state

lemma bankWord_disabled {w width : Nat} (within : width ≤ w + 1)
    (body : List (GateSpec (SharedEEA.encoding width))) (state : RuntimeBank.Prefix w)
    (disabled : (source within state.2.1).2.2.1 = false) :
    stepList (bankWord within body) state = state := by
  rw [bankWord_step, intrinsicStep_disabled width body _ disabled, assemble_source_complement]

private lemma intrinsicWord_append (width : Nat)
    (first second : List (GateSpec (SharedEEA.encoding width))) :
    intrinsicWord width (first ++ second) =
      intrinsicWord width first ++ intrinsicWord width second :=
  stored_native_mapped_append_of (Runtime.normalWord width)
    (ControlledResidentReuse.layout width).placeGate
    (Runtime.normalWord_append width) first second

private lemma capacityWord_append {width capacity : Nat} (within : width ≤ capacity)
    (first second : List (GateSpec (SharedEEA.encoding width))) :
    capacityWord within (first ++ second) =
      capacityWord within first ++ capacityWord within second :=
  stored_native_mapped_append_of
    (fun items : List (GateSpec (SharedEEA.encoding width)) =>
      (intrinsicWord width items).map
        (GateSpec.prodLeft (finIdentity (subsystem within).complementWidth)))
    (full within).placeGate
    (stored_native_mapped_append_of (intrinsicWord width)
      (GateSpec.prodLeft (finIdentity (subsystem within).complementWidth))
      (intrinsicWord_append width)) first second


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

/-- A fixed body, rather than its source or a mathematical witness, supplies every stored arm. -/
def placeChunks {w width : Nat} (within : width ≤ w + 1)
    (body : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1))) :
    List (StoredNative.Chunk (RuntimeBank.prefixEncoding w) (w + 1)) :=
  body.map fun chunk => ⟨chunk.selector, bankWord within chunk.gates⟩

/-- The actual paid main modulus load and length stage both receive genuine Reuse placement. -/
def forwardChunks {w width : Nat} (within : width ≤ w + 1) :=
  placeChunks within
    (Runtime.sourceLoadChunks within ++ [⟨none, InitialLengthWrite.gates width⟩])

/-- Fresh reverse copies and clears accompany the literal reverse after complete native lowering. -/
def backwardChunks {w width : Nat} (within : width ≤ w + 1) :=
  StoredNative.reverseChunks (forwardChunks within)

/-- Real paid source selection commutes with that entire fixed physical placement. -/
lemma word_placeChunks {w width : Nat} (within : width ≤ w + 1)
    {ctx : RuntimeCtx .quantum} (inputs : Fin (w + 1) → CInputRef ctx .bit)
    (original : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1)))
    (store : Store ctx) :
    StoredNative.word inputs (placeChunks within original) store =
      bankWord within (StoredNative.word inputs original store) := by
  induction original with
  | nil => rfl
  | cons chunk rest ih =>
      simp only [placeChunks, List.map_cons, StoredNative.word, List.flatMap_cons] at ih ⊢
      rw [ih, bankWord_append]
      congr 1
      cases selector : chunk.selector with
      | none => simp only [StoredNative.selected, selector]
      | some index =>
          simp only [StoredNative.selected, selector]
          cases (store.read (inputs index)).toBool <;> rfl

private lemma word_placeChunks_of {w width : Nat} (within : width ≤ w + 1)
    {ctx : RuntimeCtx .quantum} (inputs : Fin (w + 1) → CInputRef ctx .bit)
    (original : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1)))
    (store : Store ctx) {literal : List (GateSpec (SharedEEA.encoding width))}
    (source : StoredNative.word inputs original store = literal) :
    StoredNative.word inputs (placeChunks within original) store = bankWord within literal :=
  (word_placeChunks within inputs original store).trans (congrArg (bankWord within) source)

/-- Original stored p selects the original main-mask and length words at the actual Reuse roles. -/
lemma forward_word_stored (modulus w : Nat) (within : modulus.size ≤ w + 1)
    {ctx : RuntimeCtx .quantum} (input : CInputRef ctx (.unsignedWord (w + 1)))
    (store : Store ctx) (read : (store.read input).toNat = modulus) :
    StoredNative.word (Runtime.modulusInputs input) (forwardChunks within) store =
      bankWord within
        (Work1Constant.gates modulus.size (BitVec.equivFin (InitialPortProgram.mask modulus)) ++
          InitialLengthWrite.gates modulus.size) := by
  exact word_placeChunks_of within (Runtime.modulusInputs input)
    (Runtime.sourceLoadChunks within ++ [⟨none, InitialLengthWrite.gates modulus.size⟩])
    store (@Runtime.SourceWord.stored_modulus_main_length_word modulus w within ctx input
      store read)

/-- Fresh source reads select the reverse of the fully lowered original reused native word. -/
lemma backward_word_stored (modulus w : Nat) (within : modulus.size ≤ w + 1)
    {ctx : RuntimeCtx .quantum} (input : CInputRef ctx (.unsignedWord (w + 1)))
    (store : Store ctx) (read : (store.read input).toNat = modulus) :
    StoredNative.word (Runtime.modulusInputs input) (backwardChunks within) store =
      (bankWord within
        (Work1Constant.gates modulus.size (BitVec.equivFin (InitialPortProgram.mask modulus)) ++
          InitialLengthWrite.gates modulus.size)).reverse := by
  have reversed : StoredNative.word (Runtime.modulusInputs input) (backwardChunks within) store =
      (StoredNative.word (Runtime.modulusInputs input) (forwardChunks within) store).reverse :=
    StoredNative.word_reverse (Runtime.modulusInputs input) (forwardChunks within) store
  have literal := forward_word_stored modulus w within input store read
  exact reversed.trans
    (congrArg (@List.reverse (GateSpec (RuntimeBank.prefixEncoding w))) literal)

private lemma optionalCount_placeChunks {w width : Nat} (within : width ≤ w + 1)
    (original : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1))) :
    StoredNative.optionalCount (placeChunks within original) =
      StoredNative.optionalCount original :=
  stored_native_relocated_count (bankWord within) original

lemma forward_optionalCount_le {w width : Nat} (within : width ≤ w + 1) :
    StoredNative.optionalCount (forwardChunks within) ≤ width + 3 := by
  let original : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1)) :=
    Runtime.sourceLoadChunks within ++ [⟨none, InitialLengthWrite.gates width⟩]
  have reused := optionalCount_placeChunks within original
  have normal := Runtime.bankChunks_optionalCount within original
  exact (reused.trans normal.symm).le.trans (Runtime.forwardChunks_optionalCount_le within)

variable {w width : Nat} (within : width ≤ w + 1)
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (input : CInputRef ctx (.unsignedWord (w + 1))) (scratch : CWriteRef ctx .bit)

/-- A genuine fixed reused child reads the same original p through real paid source leaves. -/
def forwardCode (allowAllocation : Bool := true) :
    Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  StoredNative.code (allowAllocation := allowAllocation) (QubitLayout.canonical _) sameWires
    (Runtime.modulusInputs input) scratch (forwardChunks within)

/-- The reused backward is a fresh paid classical schedule with original native adjoints. -/
def backwardCode (allowAllocation : Bool := true) :
    Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  StoredNative.code (allowAllocation := allowAllocation) (QubitLayout.canonical _) sameWires
    (Runtime.modulusInputs input) scratch (backwardChunks within)

/-- The forward/backward pair really executes both independently paid schedules. -/
def pairCode (allowAllocation : Bool := true) :
    Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  .seq (forwardCode within sameWires input scratch allowAllocation)
    (backwardCode within sameWires input scratch allowAllocation)

/-- The complete actual two-direction record retains all new copies and clears in order. -/
def pairRecord (store : Store ctx) (allowAllocation : Bool := true) :
    Store ctx × (pairCode (services := services) within sameWires input scratch
      allowAllocation).Path :=
  Circuit.sequenceStoreRecord
    (forwardCode within sameWires input scratch allowAllocation)
    (backwardCode within sameWires input scratch allowAllocation)
    (StoredNative.record (allowAllocation := allowAllocation) (services := services)
      (QubitLayout.canonical _) sameWires (Runtime.modulusInputs input) scratch
      (forwardChunks within))
    (StoredNative.record (allowAllocation := allowAllocation) (services := services)
      (QubitLayout.canonical _) sameWires (Runtime.modulusInputs input) scratch
      (backwardChunks within)) store

/-- Exact phase-sensitive cancellation of the actual reused native words beside fresh histories. -/
lemma forward_backward_operator (store : Store ctx)
    (separate : scratch.key ∉ input.storageKeys)
    (environment : OracleModel.empty.Interpretation) (allowAllocation : Bool := true) :
    StoredNative.operator (allowAllocation := allowAllocation) (services := services)
        (QubitLayout.canonical _) sameWires (Runtime.modulusInputs input) scratch
        (backwardChunks within)
        (StoredNative.record (allowAllocation := allowAllocation) (services := services)
          (QubitLayout.canonical _) sameWires (Runtime.modulusInputs input) scratch
          (forwardChunks within) store).1 environment *
      StoredNative.operator (allowAllocation := allowAllocation) (services := services)
        (QubitLayout.canonical _) sameWires (Runtime.modulusInputs input) scratch
        (forwardChunks within) store environment = 1 :=
  NativeReverse.paid_reverse_operator (RuntimeBank.prefixEncoding w) (bank_encoding_total w)
    (QubitLayout.canonical _) sameWires (Runtime.modulusInputs input) scratch
    (forwardChunks within) store (fun _ => separate) environment allowAllocation

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

/-- The reused forward preserves arbitrary complete original CQ labels and all paid outcomes. -/
lemma forwardCode_execute (environment : (StoredBits.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (allowAllocation : Bool := true) :
    (forwardCode within sameWires input scratch allowAllocation).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (StoredNative.operator (allowAllocation := allowAllocation) (services := services)
          (QubitLayout.canonical _) sameWires (Runtime.modulusInputs input) scratch
          (forwardChunks within) entry.1 environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let actual := StoredNative.record (allowAllocation := allowAllocation)
            (services := services) (QubitLayout.canonical _) sameWires
            (Runtime.modulusInputs input) scratch (forwardChunks within) entry.1
          (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  StoredNative.code_execute (allowAllocation := allowAllocation) (QubitLayout.canonical _)
    sameWires (Runtime.modulusInputs input) scratch (forwardChunks within)
    environment Reference state

/-- The actual reverse preserves its own fresh chronological outputs beside all old CQ data. -/
lemma backwardCode_execute (environment : (StoredBits.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (allowAllocation : Bool := true) :
    (backwardCode within sameWires input scratch allowAllocation).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (StoredNative.operator (allowAllocation := allowAllocation) (services := services)
          (QubitLayout.canonical _) sameWires (Runtime.modulusInputs input) scratch
          (backwardChunks within) entry.1 environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let actual := StoredNative.record (allowAllocation := allowAllocation)
            (services := services) (QubitLayout.canonical _) sameWires
            (Runtime.modulusInputs input) scratch (backwardChunks within) entry.1
          (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  StoredNative.code_execute (allowAllocation := allowAllocation) (QubitLayout.canonical _)
    sameWires (Runtime.modulusInputs input) scratch (backwardChunks within)
    environment Reference state

/-- The genuine reused pair restores the entire arbitrary quantum/reference block while
retaining both actual classical histories; original source p is retained by real separation. -/
lemma pairCode_execute (environment : (StoredBits.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (separate : scratch.key ∉ input.storageKeys) (allowAllocation : Bool := true) :
    (pairCode (services := services) within sameWires input scratch allowAllocation).execute
        environment Reference state =
      state.mapClassical (fun entry =>
        let actual := pairRecord (services := services) within sameWires input scratch
          entry.1 allowAllocation
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  exact NativePair.native_paid_pair_execute (RuntimeBank.prefixEncoding w)
    (QubitLayout.canonical _) sameWires (Runtime.modulusInputs input) scratch
    (forwardChunks within) (bank_encoding_total w) (fun _ => separate)
    environment Reference state allowAllocation

/-- Genuine reuse does not remove any paid source copies or either scratch clear. -/
lemma forward_classical_weight_le (allowAllocation : Bool)
    (path : (forwardCode (services := services) within sameWires input scratch
      allowAllocation).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((forwardCode within sameWires input scratch allowAllocation).resourcePool path) ≤
        3 * (width + 3) := by
  have actual := StoredNative.code_classical_weight (allowAllocation := allowAllocation)
    (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width) sameWires
    (Runtime.modulusInputs input) scratch (forwardChunks within) path
  exact actual.le.trans (Nat.mul_le_mul_left 3 (forward_optionalCount_le within))

/-- Reversing fully lowered native gates still pays new reads and clears for every source slot. -/
lemma backward_classical_weight_le (allowAllocation : Bool)
    (path : (backwardCode (services := services) within sameWires input scratch
      allowAllocation).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((backwardCode within sameWires input scratch allowAllocation).resourcePool path) ≤
        3 * (width + 3) := by
  have actual := StoredNative.code_classical_weight (allowAllocation := allowAllocation)
    (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width) sameWires
    (Runtime.modulusInputs input) scratch (backwardChunks within) path
  have selectors : StoredNative.optionalCount (backwardChunks within) =
      StoredNative.optionalCount (forwardChunks within) :=
    StoredNative.optionalCount_reverse (forwardChunks within)
  exact actual.le.trans ((congrArg (fun value : Nat => 3 * value) selectors).le.trans
    (Nat.mul_le_mul_left 3 (forward_optionalCount_le within)))

end

end Inversion.Runtime.Reuse

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
