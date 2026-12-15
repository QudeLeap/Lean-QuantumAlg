/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Read
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Adder
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Reduction.Stages.First
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Reduction.Coherent
import all QuantumAlg.Components.Encoded.Circuit.Placement

/-!
# Actual full-capacity controlled addition and the two original flag gates

The real program computes the conjunction of the two original controls into
the original clean flag, executes the stored-offset adder and clears that
same flag by a second paid Toffoli. The measured adder is never inverted.
The wider-word correspondence retains its complete dirty/helper/frame action;
width one uses its real stored-bit CNOT on the same complete physical bank.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Dyadic

noncomputable section

open Execution EncodedBit GateSpec Instruction

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- The original conjunction is written and later erased by this actual native Toffoli. -/
def toggle (layout : Measured.Reduction.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  .unitary (native physical sameWires layout.toggleFlagGates)

/-- Only actual offset and record refs construct the controlled full-capacity program. -/
def code (layout : Measured.Reduction.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  (toggle layout physical sameWires).seq
    ((Adder.code layout.adderLayout physical sameWires source output).seq
      (toggle layout physical sameWires))

/-- Positive wider capacities execute the original actual streaming prefix and repair tail. -/
lemma capacity_dyadic_code_wide (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    code (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source output =
      (toggle layout physical sameWires).seq
        ((Adder.wideCode layout.adderLayout wide physical sameWires source output).seq
          (toggle layout physical sameWires)) := by
  unfold code
  rw [Adder.code_wide layout.adderLayout wide]
  rfl

/-- The theorem-side original word records both real flag gates around the original adder. -/
def originalWord (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (constant : BitVec width) : List (Instruction encoding (width - 2)) :=
  [.native layout.toggleFlagGates] ++ layout.adderLayout.adderWord wide constant ++
    [.native layout.toggleFlagGates]

/-- The first flag gate acts on the same complete original encoded label. -/
def enabled (layout : Measured.Reduction.Layout encoding width) (state : Data) : Data :=
  stepList layout.toggleFlagGates state

/-- The actual measured adder follows the genuine computed control. -/
def added (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (constant : BitVec width) (state : Data) : Data :=
  wordLabel (layout.adderLayout.adderWord wide constant) (enabled layout state)

/-- Both real flag gates and the original adder have this exact chronological label. -/
lemma capacity_dyadic_wordLabel (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (constant : BitVec width) (state : Data) :
    wordLabel (originalWord layout wide constant) state =
      stepList layout.toggleFlagGates (added layout wide constant state) := by
  simp only [originalWord, wordLabel_append, wordLabel, labelStep, added, enabled]

/-- The first gate retains both helpers and every original non-target frame coordinate. -/
lemma capacity_dyadic_enabled_frame (layout : Measured.Reduction.Layout encoding width)
    (state : Data) (clean : ∀ helper, (layout.clean helper).get state = false) :
    layout.FrameInvariant state (enabled layout state) :=
  Measured.Reduction.Layout.frameInvariant_toggle
    (Measured.Reduction.Layout.frameInvariant_initial layout state clean)

/-- The original adder restores both helpers, all arbitrary dirty ports and both active controls. -/
lemma capacity_dyadic_added_frame (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (constant : BitVec width) (state : Data)
    (clean : ∀ helper, (layout.clean helper).get state = false) :
    layout.FrameInvariant state (added layout wide constant state) :=
  Measured.Reduction.Layout.frameInvariant_adder
    (capacity_dyadic_enabled_frame layout state clean) wide constant

/-- The complete full-capacity word retains every non-target coordinate of the original frame. -/
lemma capacity_dyadic_frame (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (constant : BitVec width) (state : Data)
    (clean : ∀ helper, (layout.clean helper).get state = false) :
    layout.FrameInvariant state (wordLabel (originalWord layout wide constant) state) := by
  rw [capacity_dyadic_wordLabel]
  exact Measured.Reduction.Layout.frameInvariant_toggle
    (capacity_dyadic_added_frame layout wide constant state clean)

/-- The real first Toffoli computes the original two-control conjunction from a clean flag. -/
lemma capacity_dyadic_enabled_flag (layout : Measured.Reduction.Layout encoding width)
    (state : Data) (clean : layout.flag.get state = false) :
    layout.flag.get (enabled layout state) = layout.activeValue state := by
  change layout.flag.get (toffoliStep layout.control layout.selector layout.flag state) = _
  rw [toffoliStep_get_target, clean, Bool.false_xor]
  rfl

/-- The second paid Toffoli clears that same flag after the real measured addition. -/
lemma capacity_dyadic_flag (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (constant : BitVec width) (state : Data)
    (clean : ∀ helper, (layout.clean helper).get state = false)
    (flagClean : layout.flag.get state = false) :
    layout.flag.get (wordLabel (originalWord layout wide constant) state) = false := by
  rw [capacity_dyadic_wordLabel]
  change layout.flag.get (toffoliStep layout.control layout.selector layout.flag
    (added layout wide constant state)) = false
  rw [toffoliStep_get_target]
  change (layout.flag.get (added layout wide constant state) ^^
    layout.activeValue (added layout wide constant state)) = false
  rw [Measured.Reduction.Layout.frameInvariant_activeValue
    (capacity_dyadic_added_frame layout wide constant state clean)]
  rw [added, Measured.Reduction.Layout.reductionAdder_flag layout wide constant _
    (capacity_dyadic_enabled_frame layout state clean).clean,
    capacity_dyadic_enabled_flag layout state flagClean]
  simp

/-- At full capacity, the actual target has the independent original modular-addition value. -/
lemma capacity_dyadic_output (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (constant : BitVec width) (state : Data)
    (clean : ∀ helper, (layout.clean helper).get state = false)
    (flagClean : layout.flag.get state = false) :
    (layout.sourceWord (wordLabel (originalWord layout wide constant) state)).toNat =
      Measured.Reduction.output (2 ^ width) constant.toNat (layout.sourceWord state).toNat
        (layout.activeValue state) := by
  rw [capacity_dyadic_wordLabel, Measured.Reduction.Layout.toggleFlagGates_sourceWord,
    added, Measured.Reduction.Layout.reductionAdder_sourceWord layout wide constant _
      (capacity_dyadic_enabled_frame layout state clean).clean,
    Measured.Reduction.selected_add_nat, capacity_dyadic_enabled_flag layout state flagClean]
  rw [enabled, Measured.Reduction.Layout.toggleFlagGates_sourceWord]
  rfl

namespace One

/-- The real one-bit adder reads the stored offset and selects its fixed CNOT arm. -/
def middle (layout : Measured.Reduction.Layout encoding 1)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 1)) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  Adder.code layout.adderLayout physical sameWires source Fin.elim0

/-- The one-bit specialization is the same complete dyadic program with no outcome cells. -/
def code (layout : Measured.Reduction.Layout encoding 1)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 1)) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  Dyadic.code layout physical sameWires source Fin.elim0

/-- The real one-bit adder records its selected arm and unchanged complete Store. -/
def middleRecord (layout : Measured.Reduction.Layout encoding 1)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 1)) (store : Store ctx) :
    Store ctx × (middle (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source).Path :=
  bitRecord physical sameWires source 0 [offsetGate layout.adderLayout 0] [] store

/-- Both real flag gates surround that same selected adder record. -/
def record (layout : Measured.Reduction.Layout encoding 1)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 1)) (store : Store ctx) :
    Store ctx × (code (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source).Path :=
  (store, ((), ((middleRecord (oracles := oracles) (operations := operations)
    (services := services) layout physical sameWires source store).2, ())))

/-- The actual one-bit operator retains both flag gates around the selected stored-offset matrix. -/
def operator (layout : Measured.Reduction.Layout encoding 1)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 1)) (environment : oracles.Interpretation)
    (store : Store ctx) : UnitaryOperator ctx.register :=
  ((native physical sameWires layout.toggleFlagGates).matrix environment *
    bitOperator physical sameWires source 0 [offsetGate layout.adderLayout 0] []
      environment store) *
      (native physical sameWires layout.toggleFlagGates).matrix environment

/-- The same stored-bit adder retains every complete Store, service, History and Reference block. -/
lemma capacity_one_middle_execute (layout : Measured.Reduction.Layout encoding 1)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 1))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (middle layout physical sameWires source).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (bitOperator physical sameWires source 0 [offsetGate layout.adderLayout 0] []
          environment.quantum entry.1) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let chosen := middleRecord layout physical sameWires source entry.1
            (chosen.1, (entry.2.1, (entry.2.2, chosen.2)))) :=
  offsetBit_execute layout.adderLayout physical sameWires source 0 environment Reference state

/-- Both paid flag gates and the actual adder have this complete original joint-state equation. -/
lemma capacity_one_code_execute (layout : Measured.Reduction.Layout encoding 1)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 1))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (code layout physical sameWires source).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (operator layout physical sameWires source environment.quantum entry.1)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let chosen := record layout physical sameWires source entry.1
          (chosen.1, (entry.2.1, (entry.2.2, chosen.2)))) := by
  let flip := toggle (oracles := oracles) (operations := operations) (services := services)
    layout physical sameWires
  let add := middle (oracles := oracles) (operations := operations) (services := services)
    layout physical sameWires source
  let flipRecord : Store ctx → Store ctx × flip.Path := fun store => (store, ())
  let addRecord := middleRecord (oracles := oracles) (operations := operations)
    (services := services) layout physical sameWires source
  let flipOperator := fun (_ : Store ctx) =>
    (native physical sameWires layout.toggleFlagGates).matrix environment.quantum
  let addOperator := bitOperator physical sameWires source 0
    [offsetGate layout.adderLayout 0] [] environment.quantum
  have flipEquation (ref : Register) {history : Type} [Fintype history]
      (input : State ctx ref (services.HiddenState × history)) :
      flip.execute environment ref input =
        (input.applyUnitary fun entry => UnitaryOperator.prodTensor (flipOperator entry.1)
          (1 : UnitaryOperator ref)).mapClassical (fun entry =>
            let chosen := flipRecord entry.1
            (chosen.1, (entry.2.1, (entry.2.2, chosen.2)))) := by
    simp only [flip, toggle, Circuit.execute_unitary]
    exact ExecutionState.executionState_mapClassical_congr_decision
      _ _ _ (fun _ => rfl) _ _
  have tailEquation (ref : Register) {history : Type} [Fintype history]
      (input : State ctx ref (services.HiddenState × history)) :=
    Circuit.execute_sequenceStoreUnitaryRecord add flip addRecord flipRecord
      addOperator flipOperator environment
      (fun ref {_} _ input =>
        capacity_one_middle_execute layout physical sameWires source environment ref input)
      flipEquation ref input
  have combined := Circuit.execute_sequenceStoreUnitaryRecord flip (add.seq flip)
    flipRecord (Circuit.sequenceStoreRecord add flip addRecord flipRecord)
    flipOperator (fun store => flipOperator (addRecord store).1 * addOperator store) environment
    flipEquation tailEquation Reference state
  exact combined

/-- The complete actual one-bit execution preserves every original classical cell. -/
lemma capacity_one_record_store (layout : Measured.Reduction.Layout encoding 1)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 1)) (store : Store ctx) :
    (record (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source store).1 = store := rfl

/-- The theorem-side selected native list contains both paid Toffolis. -/
def selectedGates (layout : Measured.Reduction.Layout encoding 1) (offset : Bool) :
    List (GateSpec encoding) :=
  layout.toggleFlagGates ++
    (if offset then [offsetGate layout.adderLayout 0] else []) ++ layout.toggleFlagGates

/-- The actual selected native word changes exactly the one original target bit. -/
lemma capacity_one_selectedGates_step (layout : Measured.Reduction.Layout encoding 1)
    (offset : Bool) (state : Data) (clean : layout.flag.get state = false) :
    GateSpec.stepList (selectedGates layout offset) state =
      if offset && (layout.control.get state && layout.selector.get state)
        then (layout.target 0).flip state else state := by
  have flagControl : layout.flag.wire ≠ layout.control.wire :=
    layout.wire_ne (by intro impossible; cases impossible)
  have flagSelector : layout.flag.wire ≠ layout.selector.wire :=
    layout.wire_ne (by intro impossible; cases impossible)
  have targetControl : (layout.target 0).wire ≠ layout.control.wire :=
    layout.wire_ne (by intro impossible; cases impossible)
  have targetSelector : (layout.target 0).wire ≠ layout.selector.wire :=
    layout.wire_ne (by intro impossible; cases impossible)
  cases offset with
  | false =>
      change toffoliStep layout.control layout.selector layout.flag
        (toffoliStep layout.control layout.selector layout.flag state) = state
      exact toffoliStep_toffoliStep _ _ _ (Ne.symm flagControl) (Ne.symm flagSelector) state
  | true =>
      change toffoliStep layout.control layout.selector layout.flag
        (cnotStep layout.flag (layout.target 0)
          (toffoliStep layout.control layout.selector layout.flag state)) =
        if layout.control.get state && layout.selector.get state
          then (layout.target 0).flip state else state
      cases control : layout.control.get state <;>
        cases selector : layout.selector.get state <;>
        simp only [EncodedBit.toffoliStep, EncodedBit.cnotStep,
          get_flip_of_wire_ne layout.flag layout.control flagControl,
          get_flip_of_wire_ne layout.flag layout.selector flagSelector,
          get_flip_of_wire_ne (layout.target 0) layout.control targetControl,
          get_flip_of_wire_ne (layout.target 0) layout.selector targetSelector,
          control, selector, clean, get_flip_self, Bool.and_false, Bool.and_true,
          Bool.false_eq_true, Bool.not_false,
          Fin.isValue, ↓reduceIte]
      rw [EncodedBit.flip_comm, EncodedBit.flip_flip]

/-- The second real Toffoli restores the original clean flag. -/
lemma capacity_one_selectedGates_flag (layout : Measured.Reduction.Layout encoding 1)
    (offset : Bool) (state : Data) (clean : layout.flag.get state = false) :
    layout.flag.get (GateSpec.stepList (selectedGates layout offset) state) = false := by
  rw [capacity_one_selectedGates_step layout offset state clean]
  split
  · exact (get_flip_of_wire_ne (layout.target 0) layout.flag
      (layout.wire_ne (by intro impossible; cases impossible)) state).trans clean
  · exact clean

/-- The actual chronological matrix is exactly the selected original native list. -/
lemma capacity_one_operator_selected (layout : Measured.Reduction.Layout encoding 1)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 1)) (environment : oracles.Interpretation)
    (store : Store ctx) :
    operator layout physical sameWires source environment store =
      (native physical sameWires
        (selectedGates layout ((storedWord source store).getLsbD 0))).matrix environment := by
  simp only [operator, bitOperator, selectedGates, native, unitaryOfEqualWires_matrix,
    GateSpec.gateSpec_programList_append_matrix,
    UnitaryOperator.unitaryOperator_reindex_mul, mul_assoc, Fin.val_zero]

private lemma capacity_one_reference_ket {R Reference : Register} (action : UnitaryOperator R)
    (initial final : R.Index)
    (actual : action.applyVec (NormalizedVector.ket initial).vec =
      (NormalizedVector.ket final).vec) (reference : Reference.Index) :
    (UnitaryOperator.prodTensor action (1 : UnitaryOperator Reference)).applyVec
      (NormalizedVector.ket (R := Register.prod R Reference) (initial, reference)).vec =
        (NormalizedVector.ket (R := Register.prod R Reference) (final, reference)).vec := by
  rw [← HilbertVector.prodTensor_ket, UnitaryOperator.prodTensor_applyVec_prodTensor,
    actual, UnitaryOperator.one_applyVec, HilbertVector.prodTensor_ket]

/-- The same actual dyadic column preserves the complete external Reference. -/
lemma capacity_one_operator_reference_ket (layout : Measured.Reduction.Layout encoding 1)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 1)) (environment : oracles.Interpretation)
    (store : Store ctx) (state : Data) (clean : layout.flag.get state = false)
    {Reference : Register} (reference : Reference.Index) :
    (UnitaryOperator.prodTensor (operator layout physical sameWires source environment store)
      (1 : UnitaryOperator Reference)).applyVec
      (NormalizedVector.ket (R := ctx.register.prod Reference)
        (basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
          (physical.basisEquiv.symm (encoding.encode state)), reference)).vec =
      (NormalizedVector.ket (R := ctx.register.prod Reference)
        (basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
          (physical.basisEquiv.symm (encoding.encode
            (if (storedWord source store).getLsbD 0 &&
                (layout.control.get state && layout.selector.get state)
              then (layout.target 0).flip state else state))), reference)).vec := by
  rw [capacity_one_operator_selected]
  have actual := UnitaryCircuit.Realizes.equalWires_apply_encoded_ket
    ctx.quantumLayout sameWires
    (GateSpec.realizesList physical oracles
      (selectedGates layout ((storedWord source store).getLsbD 0)) environment) state
  rw [capacity_one_selectedGates_step layout _ state clean] at actual
  exact capacity_one_reference_ket _ _ _ actual reference

/-- At modulus two the original target has the independent modular-addition value. -/
lemma capacity_one_selectedGates_output (layout : Measured.Reduction.Layout encoding 1)
    (offset : Bool) (state : Data) (clean : layout.flag.get state = false) :
    ((layout.target 0).get (GateSpec.stepList (selectedGates layout offset) state)).toNat =
      Measured.Reduction.output 2 offset.toNat ((layout.target 0).get state).toNat
        (layout.control.get state && layout.selector.get state) := by
  rw [capacity_one_selectedGates_step layout offset state clean]
  cases offset <;> cases control : layout.control.get state <;>
    cases selector : layout.selector.get state <;> cases target : (layout.target 0).get state <;>
    simp [Measured.Reduction.output, target, get_flip_self]

/-- Both flag gates, the actual comparison and both stored adder arms contribute to syntax. -/
lemma capacity_one_code_size (layout : Measured.Reduction.Layout encoding 1)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 1)) :
    (code (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source).size = 21 := by
  change 1 + 5 + (1 +
    (offsetBit (oracles := oracles) (operations := operations) (services := services)
      layout.adderLayout physical sameWires source 0).size + 5) = 21
  rw [offsetBit_size]

/-- The same actual path pays for two Toffolis and its selected CNOT. -/
lemma capacity_one_code_selected_eventCount (layout : Measured.Reduction.Layout encoding 1)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 1)) (store : Store ctx) :
    ((code (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source).eventTrace
        (record layout physical sameWires source store).2).length =
      2 + (if (storedWord source store).getLsbD 0 then 1 else 0) := by
  have counted (selected : Bool) :
      ((code (oracles := oracles) (operations := operations) (services := services)
        layout physical sameWires source).eventTrace
        ((), ((if selected then Sum.inl () else Sum.inr ()), ()))).length =
          2 + (if selected then 1 else 0) := by
    cases selected <;> rfl
  unfold record middleRecord bitRecord
  rw [bitInput_read]
  simp only [Fin.val_zero]
  exact counted _

/-- Every syntactic one-bit path pays at most three actual native events. -/
lemma capacity_one_code_allPath_eventCount (layout : Measured.Reduction.Layout encoding 1)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 1))
    (path : (code (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source).Path) :
    ((code layout physical sameWires source).eventTrace path).length ≤ 3 := by
  rcases path with ⟨⟨⟩, branch, ⟨⟩⟩
  cases branch with
  | inl selected => change 3 ≤ 3; omega
  | inr selected => change 2 ≤ 3; omega

/-- The literal chronological trace retains both real Toffolis around the selected CNOT. -/
lemma capacity_one_code_selected_trace (layout : Measured.Reduction.Layout encoding 1)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 1)) (store : Store ctx) :
    (code (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source).eventTrace
        (record layout physical sameWires source store).2 =
      [.gate .toffoli] ++
        (if (storedWord source store).getLsbD 0 then [.gate .cnot] else []) ++
          [.gate .toffoli] := by
  have traced (selected : Bool) :
      (code (oracles := oracles) (operations := operations) (services := services)
        layout physical sameWires source).eventTrace
        ((), ((if selected then Sum.inl () else Sum.inr ()), ())) =
      [.gate .toffoli] ++ (if selected then [.gate .cnot] else []) ++ [.gate .toffoli] := by
    cases selected <;> rfl
  unfold record middleRecord bitRecord
  rw [bitInput_read]
  simp only [Fin.val_zero]
  exact traced _

/-- Arbitrary gate durations retain the exact actual three-stage dependency order. -/
lemma capacity_one_code_selected_depth (layout : Measured.Reduction.Layout encoding 1)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 1)) (store : Store ctx)
    (duration : Resource.Event (.quantum AlgorithmGate.model oracles operations services) → Nat) :
    (code layout physical sameWires source).depth duration
        (record layout physical sameWires source store).2 =
      duration (.gate .toffoli) +
        (if (storedWord source store).getLsbD 0 then duration (.gate .cnot) else 0) +
          duration (.gate .toffoli) := by
  have timed (selected : Bool) :
      (code layout physical sameWires source).depth duration
        ((), ((if selected then Sum.inl () else Sum.inr ()), ())) =
      duration (.gate .toffoli) + (if selected then duration (.gate .cnot) else 0) +
        duration (.gate .toffoli) := by
    cases selected with
    | false =>
        change (duration (.gate .toffoli) + 0) + (0 + (duration (.gate .toffoli) + 0)) = _
        simp
    | true =>
        change (duration (.gate .toffoli) + 0) +
          ((duration (.gate .cnot) + 0) + (duration (.gate .toffoli) + 0)) = _
        simp [Nat.add_assoc]
  unfold record middleRecord bitRecord
  rw [bitInput_read]
  simp only [Fin.val_zero]
  exact timed _


end One

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Dyadic
