/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Record
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Execution
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.EncodedPower

/-! # Physical source carrier and full reference execution

The constructor consumes actual caller references; arithmetic interpretations do not select code.
The original physical bank and chronological records remain present [GN96, 9511007.tex:214-266].
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage
noncomputable section
open Execution Execution.Instrument EncodedBit
open EncodedBit.MeasuredUncompute
open MAU.Addition.Gidney.Measured.Instruction
open ShortDLP.CompiledMAU.Recycling
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction
open MAU.Exponentiation.Gidney.Measured.Runtime
open NormalizedVector ClassicalRoutines.Modular
attribute [local instance] Classical.decEq
open scoped BigOperators
variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

lemma positive_operator (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell (width + 1)) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell (width + 1)) (.unsignedWord (width + 1)))
    (modulus : CInputRef (StageCtx caller noQuantum m ell (width + 1)) (.unsignedWord (width + 2)))
    (position : Fin bits) (environment : model.Environment) :
    let chosen := actual caller noQuantum m ell (width + 1) inverse outputs base modulus
      position environment
    let child := Power.positiveActual (oracles := .empty) (services := .empty)
      (Physical.layout (width + 1)) (Physical.qubits (width + 1))
      (context_wires caller noQuantum m ell (width + 1)) base modulus position.rev.val environment
    letI : Fintype chosen.1 := chosen.2.1
    letI : Fintype child.1 := child.2.1
    ∀ original outcome, chosen.2.2.operator original outcome =
      tailOperator caller noQuantum m ell (width + 1) inverse outputs position environment
          original.1 outcome.2.2 * child.2.2.operator original outcome.2.1 *
        ((single caller noQuantum m ell (width + 1) Gate.HOp).matrix environment.quantum :
          HilbertOperator (StageCtx caller noQuantum m ell (width + 1)).register) := by
  dsimp only
  intro original outcome
  let child := Power.positiveActual (oracles := .empty) (services := .empty)
    (Physical.layout (width + 1)) (Physical.qubits (width + 1))
    (context_wires caller noQuantum m ell (width + 1)) base modulus position.rev.val environment
  let : Fintype child.1 := child.2.1
  have same := Power.power_positive_store (oracles := .empty) (services := .empty)
    (Physical.layout (width + 1)) (Physical.qubits (width + 1))
    (context_wires caller noQuantum m ell (width + 1)) base modulus position.rev.val environment
    original outcome.2.1
  exact congrArg (fun returned =>
    tailOperator caller noQuantum m ell (width + 1) inverse outputs position environment
        returned outcome.2.2 *
      child.2.2.operator original outcome.2.1 *
      ((single caller noQuantum m ell (width + 1) Gate.HOp).matrix environment.quantum :
        HilbertOperator (StageCtx caller noQuantum m ell (width + 1)).register)) same

lemma blocks (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (StageCtx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (position : Fin bits) (environment : model.Environment) :
    let chosen := actual caller noQuantum m ell width inverse outputs base modulus position
      environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ (Reference : Register) (History : Type) [Fintype History]
      (state : State (StageCtx caller noQuantum m ell width) Reference (model.HiddenState ×
        History))
      result,
    (((program caller noQuantum m ell width inverse outputs base modulus position).execute
      environment Reference state).block result).matrix =
      ∑ original, ∑ outcome,
        if sourceFullRetainedRecord chosen.2.2.record original outcome = result then
          referenceLift Reference (chosen.2.2.operator (original.1, original.2.1) outcome) *
            (state.block original).matrix *
              (referenceLift Reference
                (chosen.2.2.operator (original.1, original.2.1) outcome)).conjTranspose else 0 := by
  dsimp only
  intro Reference History _ state result
  let chosen := actual caller noQuantum m ell width inverse outputs base modulus position
    environment
  let : Fintype chosen.1 := chosen.2.1
  exact chosen.2.2.blocks Reference state result

namespace WordCarrier

/-- The independent scalar identity for the negative Hadamard column. -/
lemma hadamard_minus_value (scale left right : Complex) :
    scale * ((-1) * right + left) = scale * left + (-scale) * right := by ring

/-- The actual native H image of the physical control-0 source column. -/
lemma hadamard_zero_column (width : Nat)
    (environment : OracleModel.empty.Interpretation) (seed : Fin (2 ^ width))
    (row : (Physical.qubits width).toQuantum.register.Index) :
    ((Placement.physicalSingle width Gate.HOp).matrix environment :
      HilbertOperator (Physical.qubits width).toQuantum.register) row
        (EncodedPower.WordCarrier.embedding width (0, seed)) =
    invSqrt2 * (NormalizedVector.ket (R := (Physical.qubits width).toQuantum.register)
      (EncodedPower.WordCarrier.embedding width (0, seed))).vec row +
    invSqrt2 * (NormalizedVector.ket (R := (Physical.qubits width).toQuantum.register)
      (EncodedPower.WordCarrier.embedding width (1, seed))).vec row := by
  have action := Physical.cleanLabel_hadamard width false (BitVec.ofFin seed)
    .empty environment
  have actual := congrArg (fun vector : HilbertVector (Physical.qubits width).toQuantum.register =>
    vector row) action
  change HilbertOperator.applyVec (R := (Physical.qubits width).toQuantum.register)
    ((Placement.physicalSingle width Gate.HOp).matrix environment)
    (NormalizedVector.ket (R := (Physical.qubits width).toQuantum.register)
      (EncodedPower.WordCarrier.embedding width (0, seed))).vec row =
    invSqrt2 * ((1 : Complex) * (NormalizedVector.ket
      (R := (Physical.qubits width).toQuantum.register)
      (EncodedPower.WordCarrier.embedding width (0, seed))).vec row +
    (NormalizedVector.ket (R := (Physical.qubits width).toQuantum.register)
      (EncodedPower.WordCarrier.embedding width (1, seed))).vec row) at actual
  rw [HilbertOperator.applyVec_ket (R := (Physical.qubits width).toQuantum.register)] at actual
  simpa only [one_mul, mul_add] using actual

/-- The actual native H image of the physical control-1 source column. -/
lemma hadamard_one_column (width : Nat)
    (environment : OracleModel.empty.Interpretation) (seed : Fin (2 ^ width))
    (row : (Physical.qubits width).toQuantum.register.Index) :
    ((Placement.physicalSingle width Gate.HOp).matrix environment :
      HilbertOperator (Physical.qubits width).toQuantum.register) row
        (EncodedPower.WordCarrier.embedding width (1, seed)) =
    invSqrt2 * (NormalizedVector.ket (R := (Physical.qubits width).toQuantum.register)
      (EncodedPower.WordCarrier.embedding width (0, seed))).vec row +
    (-invSqrt2) * (NormalizedVector.ket (R := (Physical.qubits width).toQuantum.register)
      (EncodedPower.WordCarrier.embedding width (1, seed))).vec row := by
  have action := Physical.cleanLabel_hadamard width true (BitVec.ofFin seed)
    .empty environment
  have actual := congrArg (fun vector : HilbertVector (Physical.qubits width).toQuantum.register =>
    vector row) action
  change HilbertOperator.applyVec (R := (Physical.qubits width).toQuantum.register)
    ((Placement.physicalSingle width Gate.HOp).matrix environment)
    (NormalizedVector.ket (R := (Physical.qubits width).toQuantum.register)
      (EncodedPower.WordCarrier.embedding width (1, seed))).vec row =
    invSqrt2 * ((-1 : Complex) * (NormalizedVector.ket
      (R := (Physical.qubits width).toQuantum.register)
      (EncodedPower.WordCarrier.embedding width (1, seed))).vec row +
    (NormalizedVector.ket (R := (Physical.qubits width).toQuantum.register)
      (EncodedPower.WordCarrier.embedding width (0, seed))).vec row) at actual
  rw [HilbertOperator.applyVec_ket (R := (Physical.qubits width).toQuantum.register)] at actual
  exact actual.trans (hadamard_minus_value _ _ _)

lemma physical_hadamard_intertwines (width : Nat) (environment : OracleModel.empty.Interpretation) :
    ((Placement.physicalSingle width Gate.HOp).matrix environment :
        HilbertOperator (Physical.qubits width).toQuantum.register) *
      BasisEmbedding.matrix (EncodedPower.WordCarrier.embedding width) =
    BasisEmbedding.matrix (EncodedPower.WordCarrier.embedding width) *
      (UnitaryOperator.prodTensor Gate.HOp
        (1 : UnitaryOperator (Qubits width)) :
          HilbertOperator ((Qubits 1).prod (Qubits width))) := by
  apply BasisEmbedding.intertwines_of_columns
    (R := (Physical.qubits width).toQuantum.register)
    (S := (Qubits 1).prod (Qubits width))
  intro row column
  rw [Measured.Carrier.tensor_column_sum
    (R := (Physical.qubits width).toQuantum.register) (S := Qubits width)]
  rcases column with ⟨bit, seed⟩
  rw [Measured.Carrier.hadamard_row_zero, Measured.Carrier.hadamard_row_one]
  fin_cases bit
  · exact hadamard_zero_column width environment seed row
  · exact hadamard_one_column width environment seed row

lemma physical_phase_intertwines (width : Nat) (angle : Real)
    (environment : OracleModel.empty.Interpretation) :
    ((Placement.physicalSingle width (phaseGateOp angle)).matrix environment :
        HilbertOperator (Physical.qubits width).toQuantum.register) *
      BasisEmbedding.matrix (EncodedPower.WordCarrier.embedding width) =
    BasisEmbedding.matrix (EncodedPower.WordCarrier.embedding width) *
      (UnitaryOperator.prodTensor (phaseGateOp angle)
        (1 : UnitaryOperator (Qubits width)) :
          HilbertOperator ((Qubits 1).prod (Qubits width))) := by
  apply BasisEmbedding.intertwines_of_columns
  intro row column
  rw [Measured.Carrier.tensor_column_sum]
  rcases column with ⟨bit, seed⟩
  have action := Physical.cleanLabel_phase width (finTwoEquiv bit) (BitVec.ofFin seed)
    angle .empty environment
  have actual := congrArg
    (fun vector : HilbertVector (Physical.qubits width).toQuantum.register => vector row) action
  change HilbertOperator.applyVec
    ((Placement.physicalSingle width (phaseGateOp angle)).matrix environment)
      (NormalizedVector.ket (EncodedPower.WordCarrier.embedding width (bit, seed))).vec row = _
        at actual
  rw [HilbertOperator.applyVec_ket] at actual
  fin_cases bit
  · change _ = (1 : ℂ) * (NormalizedVector.ket (EncodedPower.WordCarrier.embedding width (0,
    seed))).vec row at actual
    change _ = (1 : ℂ) * (NormalizedVector.ket (EncodedPower.WordCarrier.embedding width (0,
      seed))).vec row +
      (0 : ℂ) * (NormalizedVector.ket (EncodedPower.WordCarrier.embedding width (1, seed))).vec row
    simpa only [one_mul, zero_mul, add_zero] using actual
  · change _ = Complex.exp ((angle : Complex) * Complex.I) *
      (NormalizedVector.ket (EncodedPower.WordCarrier.embedding width (1, seed))).vec row at actual
    change _ = (0 : ℂ) * (NormalizedVector.ket (EncodedPower.WordCarrier.embedding width (0,
      seed))).vec row +
      Complex.exp ((angle : Complex) * Complex.I) *
        (NormalizedVector.ket (EncodedPower.WordCarrier.embedding width (1, seed))).vec row
    simpa only [zero_mul, zero_add] using actual

end WordCarrier

lemma head_word_intertwines (environment : OracleModel.empty.Interpretation) :
    ((single caller noQuantum m ell width Gate.HOp).matrix environment :
        HilbertOperator (StageCtx caller noQuantum m ell width).register) *
      BasisEmbedding.matrix (EncodedPower.wordEmbedding (StageCtx caller noQuantum m ell width)
        width (context_wires caller noQuantum m ell width)) =
    BasisEmbedding.matrix (EncodedPower.wordEmbedding (StageCtx caller noQuantum m ell width)
      width (context_wires caller noQuantum m ell width)) *
      (UnitaryOperator.prodTensor Gate.HOp (1 : UnitaryOperator (Qubits width)) :
        HilbertOperator ((Qubits 1).prod (Qubits width))) := by
  rw [Measured.Placement.measuredSingle_matrix]
  exact ShortDLP.CompiledMAU.Recycling.Placement.reindex_intertwines _ _ _ _
    (WordCarrier.physical_hadamard_intertwines width environment)

lemma phase_word_intertwines (angle : Real)
    (environment : OracleModel.empty.Interpretation) :
    ((single caller noQuantum m ell width (phaseGateOp angle)).matrix environment :
        HilbertOperator (StageCtx caller noQuantum m ell width).register) *
      BasisEmbedding.matrix (EncodedPower.wordEmbedding (StageCtx caller noQuantum m ell width)
        width (context_wires caller noQuantum m ell width)) =
    BasisEmbedding.matrix (EncodedPower.wordEmbedding (StageCtx caller noQuantum m ell width)
      width (context_wires caller noQuantum m ell width)) *
      (UnitaryOperator.prodTensor (phaseGateOp angle) (1 : UnitaryOperator (Qubits width)) :
        HilbertOperator ((Qubits 1).prod (Qubits width))) := by
  rw [Measured.Placement.measuredSingle_matrix]
  exact ShortDLP.CompiledMAU.Recycling.Placement.reindex_intertwines _ _ _ _
    (WordCarrier.physical_phase_intertwines width angle environment)

lemma word_reset_label (label : ((Qubits 1).prod (Qubits width)).Index) :
    resetLabel (Physical.layout width).control (EncodedPower.WordCarrier.physicalLabel width
      label) =
      EncodedPower.WordCarrier.physicalLabel width (0, label.2) := by
  rcases label with ⟨bit, seed⟩
  unfold resetLabel EncodedPower.WordCarrier.physicalLabel
  rw [Physical.cleanLabel_control]
  fin_cases bit
  · rfl
  · change (Physical.layout width).control.flip
      (Physical.cleanLabel width true (BitVec.ofFin seed)) = _
    rw [Physical.cleanLabel_control_flip]
    rfl

lemma word_readout_ket (environment : OracleModel.empty.Interpretation)
    (outcome : Fin ((StageCtx caller noQuantum m ell width).quantumLayout.wire
      (control caller noQuantum m ell width)).dimension)
    (Reference : Register)
    (column : (((Qubits 1).prod (Qubits width)).prod Reference).Index) :
    (krausOperator (oracles := .empty) (control caller noQuantum m ell width)
      (control_qubit caller noQuantum m ell width)
      environment outcome Reference).applyVec
        (NormalizedVector.ket
          (EncodedPower.wordJointEmbedding (StageCtx caller noQuantum m ell width) width
            (context_wires caller noQuantum m ell width) Reference column)).vec =
      (NormalizedVector.invSqrt2 * character
        (placedOutcome (Physical.layout width).control (Physical.qubits width)
          (StageCtx caller noQuantum m ell width) (context_wires caller noQuantum m ell width)
            outcome)
        (finTwoEquiv column.1.1)) •
        (NormalizedVector.ket
          (EncodedPower.wordJointEmbedding (StageCtx caller noQuantum m ell width) width
            (context_wires caller noQuantum m ell width) Reference
            ((0, column.1.2), column.2))).vec := by
  rcases column with ⟨label, reference⟩
  rw [readoutKraus_eq_placed]
  have actual := placedKraus_coherent_reference (oracles := .empty) (Physical.layout width).control
    (Physical.qubits width) (StageCtx caller noQuantum m ell width)
    (context_wires caller noQuantum m ell width) environment outcome
    (fun _ : Unit => EncodedPower.WordCarrier.physicalLabel width label) (fun _ => reference)
      (fun _ => 1)
  change (placedKraus (oracles := .empty) (Physical.layout width).control (Physical.qubits width)
      (StageCtx caller noQuantum m ell width) (context_wires caller noQuantum m ell width)
      environment outcome Reference).applyVec
      (encodedExpansion (Physical.qubits width) (context_wires caller noQuantum m ell width)
        (fun _ : Unit => EncodedPower.WordCarrier.physicalLabel width label) (fun _ =>
          reference) (fun _ => 1)) =
      encodedExpansion (Physical.qubits width) (context_wires caller noQuantum m ell width)
        (fun _ : Unit => resetLabel (Physical.layout width).control
          (EncodedPower.WordCarrier.physicalLabel width label)) (fun _ => reference)
        (fun _ => 1 * (NormalizedVector.invSqrt2 * character
          (placedOutcome (Physical.layout width).control (Physical.qubits width)
            (StageCtx caller noQuantum m ell width) (context_wires caller noQuantum m ell width)
              outcome)
          ((Physical.layout width).control.get (EncodedPower.WordCarrier.physicalLabel width
            label)))) at actual
  have labels :
      (fun _ : Unit => resetLabel (Physical.layout width).control
        (EncodedPower.WordCarrier.physicalLabel width label)) =
      (fun _ : Unit => EncodedPower.WordCarrier.physicalLabel width (0, label.2)) := by
    funext _
    exact word_reset_label width label
  have selected : (Physical.layout width).control.get (EncodedPower.WordCarrier.physicalLabel
    width label) =
      finTwoEquiv label.1 := Physical.cleanLabel_control width _ _
  rw [labels, selected] at actual
  simpa only [one_mul, EncodedPower.word_expansion, one_smul] using actual

lemma word_readout_matrix (environment : OracleModel.empty.Interpretation)
    (outcome : Fin ((StageCtx caller noQuantum m ell width).quantumLayout.wire
      (control caller noQuantum m ell width)).dimension) (Reference : Register) :
    krausOperator (oracles := .empty) (control caller noQuantum m ell width)
        (control_qubit caller noQuantum m ell width) environment outcome Reference *
      BasisEmbedding.matrix
        (EncodedPower.wordJointEmbedding (StageCtx caller noQuantum m ell width) width
          (context_wires caller noQuantum m ell width) Reference) =
    BasisEmbedding.matrix
        (EncodedPower.wordJointEmbedding (StageCtx caller noQuantum m ell width) width
          (context_wires caller noQuantum m ell width) Reference) *
      readoutSource (S := Qubits width)
        (placedOutcome (Physical.layout width).control (Physical.qubits width)
          (StageCtx caller noQuantum m ell width) (context_wires caller noQuantum m ell width)
            outcome)
        Reference := by
  apply intertwines_of_ket_images
    (R := (StageCtx caller noQuantum m ell width).register.prod Reference)
    (S := ((Qubits 1).prod (Qubits width)).prod Reference) _ _ _
    (fun column => ((0, column.1.2), column.2))
    (fun column => NormalizedVector.invSqrt2 * character
      (placedOutcome (Physical.layout width).control (Physical.qubits width)
        (StageCtx caller noQuantum m ell width) (context_wires caller noQuantum m ell width)
          outcome)
      (finTwoEquiv column.1.1))
  · exact word_readout_ket caller noQuantum m ell width environment outcome Reference
  · exact readoutSource_entry _ Reference

lemma word_phase_matrix (width : Nat) (angle : Real) :
    (UnitaryOperator.prodTensor (phaseGateOp angle) (1 : UnitaryOperator (Qubits width)) :
      HilbertOperator ((Qubits 1).prod (Qubits width))) =
    ShortDLP.CompiledMAU.Recycling.ControlKraus.phaseBlock
      (S := Qubits width) (Complex.exp ((angle : Complex) * Complex.I)) := by
  ext row column
  rcases row with ⟨rowBit, rowSeed⟩
  rcases column with ⟨columnBit, columnSeed⟩
  fin_cases rowBit <;> fin_cases columnBit <;>
    simp [ShortDLP.CompiledMAU.Recycling.ControlKraus.phaseBlock, phaseGateOp,
      UnitaryOperator.coe_ofMatrix]

lemma word_feedbackProgram_intertwines (inverse : Bool) (separation : Nat)
    (value : CShape.Value (.finite 2)) (environment : OracleModel.empty.Interpretation) :
    ((feedbackProgram caller noQuantum m ell width inverse separation value).matrix environment :
        HilbertOperator (StageCtx caller noQuantum m ell width).register) *
      BasisEmbedding.matrix (EncodedPower.wordEmbedding (StageCtx caller noQuantum m ell width)
        width (context_wires caller noQuantum m ell width)) =
    BasisEmbedding.matrix (EncodedPower.wordEmbedding (StageCtx caller noQuantum m ell width)
      width (context_wires caller noQuantum m ell width)) *
      ShortDLP.CompiledMAU.Recycling.ControlKraus.phaseBlock (S := Qubits width)
        (ShortDLP.CompiledMAU.Recycling.FeedbackCarrier.selectedScalar inverse separation value)
          := by
  cases value with
  | finite bit =>
      by_cases selected : bit.val = 1
      · simp only [feedbackProgram, CShape.Value.toFin_finite, selected, ite_true,
          ShortDLP.CompiledMAU.Recycling.FeedbackCarrier.selectedScalar,
            ShortDLP.CompiledMAU.Recycling.FeedbackCarrier.selectedAngle]
        rw [← word_phase_matrix width]
        exact phase_word_intertwines caller noQuantum m ell width _ environment
      · simp only [feedbackProgram, CShape.Value.toFin_finite, selected, ite_false,
          ShortDLP.CompiledMAU.Recycling.FeedbackCarrier.selectedScalar,
            ShortDLP.CompiledMAU.Recycling.FeedbackCarrier.selectedAngle,
          Complex.ofReal_zero, zero_mul, Complex.exp_zero, UnitaryCircuit.identity_matrix,
          ShortDLP.CompiledMAU.Recycling.FeedbackCarrier.phaseBlock_one, Submonoid.coe_one,
            Matrix.one_mul,
          Matrix.mul_one]

/-- Independent matrix multiplication composes two physical phase intertwiners. -/
lemma phase_intertwiners_multiply {R S : Register}
    (embedding : Matrix R.Index ((Qubits 1).prod S).Index Complex)
    (native old : HilbertOperator R) (current prior : Complex)
    (head : native * embedding = embedding *
      ShortDLP.CompiledMAU.Recycling.ControlKraus.phaseBlock (S := S) current)
    (tail : old * embedding = embedding *
      ShortDLP.CompiledMAU.Recycling.ControlKraus.phaseBlock (S := S) prior) :
    (native * old) * embedding = embedding *
      ShortDLP.CompiledMAU.Recycling.ControlKraus.phaseBlock (S := S) (current * prior) := by
  rw [Matrix.mul_assoc, tail, ← Matrix.mul_assoc, head, Matrix.mul_assoc,
    ShortDLP.CompiledMAU.Recycling.FeedbackCarrier.phaseBlock_mul]

lemma word_feedbackAction_intertwines (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (position : Fin bits) (count : Nat) (bounded : count ≤ position.val)
    (environment : OracleModel.empty.Interpretation)
    (store : Store (StageCtx caller noQuantum m ell width)) :
    (feedbackAction caller noQuantum m ell width environment inverse outputs position count bounded
      store : HilbertOperator (StageCtx caller noQuantum m ell width).register) *
      BasisEmbedding.matrix (EncodedPower.wordEmbedding (StageCtx caller noQuantum m ell width)
        width (context_wires caller noQuantum m ell width)) =
    BasisEmbedding.matrix (EncodedPower.wordEmbedding (StageCtx caller noQuantum m ell width)
      width (context_wires caller noQuantum m ell width)) *
      ShortDLP.CompiledMAU.Recycling.ControlKraus.phaseBlock (S := Qubits width)
        (feedbackScalar caller noQuantum m ell width inverse outputs position count bounded
          store) :=
    by
  induction count with
  | zero =>
      simp only [feedbackAction, feedbackScalar,
        ShortDLP.CompiledMAU.Recycling.FeedbackCarrier.phaseBlock_one,
        Submonoid.coe_one, Matrix.one_mul, Matrix.mul_one]
  | succ count induction =>
      let previous := outputs ⟨count, by have bound := position.isLt; omega⟩
      let value := store.read (.storage previous.toCStorageRef)
      let current := ShortDLP.CompiledMAU.Recycling.FeedbackCarrier.selectedScalar inverse
        (position.val - count - 1)
        value
      let prior := feedbackScalar caller noQuantum m ell width inverse outputs position count
        (by omega) store
      let native : HilbertOperator (StageCtx caller noQuantum m ell width).register :=
        (feedbackProgram caller noQuantum m ell width inverse (position.val - count - 1)
          value).matrix environment
      let old : HilbertOperator (StageCtx caller noQuantum m ell width).register :=
        feedbackAction caller noQuantum m ell width environment inverse outputs position count
          (by omega) store
      let embedding :=
        BasisEmbedding.matrix (EncodedPower.wordEmbedding (StageCtx caller noQuantum m ell
          width) width (context_wires caller noQuantum m ell width))
      let source (scalar : ℂ) :=
        ShortDLP.CompiledMAU.Recycling.ControlKraus.phaseBlock (S := Qubits width) scalar
      have currentAction : native * embedding = embedding * source current :=
        word_feedbackProgram_intertwines caller noQuantum m ell width inverse
          (position.val - count - 1) value environment
      have priorAction : old * embedding = embedding * source prior := induction (by omega)
      change (native * old) * embedding = embedding * source (current * prior)
      exact phase_intertwiners_multiply embedding native old current prior currentAction priorAction

lemma word_feedbackAction_reference (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (position : Fin bits) (count : Nat) (bounded : count ≤ position.val)
    (environment : OracleModel.empty.Interpretation)
    (store : Store (StageCtx caller noQuantum m ell width)) (Reference : Register) :
    (UnitaryOperator.prodTensor
      (feedbackAction caller noQuantum m ell width environment inverse outputs position count
        bounded
        store) (1 : UnitaryOperator Reference) :
          HilbertOperator ((StageCtx caller noQuantum m ell width).register.prod Reference)) *
      BasisEmbedding.matrix
        (EncodedPower.wordJointEmbedding (StageCtx caller noQuantum m ell width) width
          (context_wires caller noQuantum m ell width) Reference) =
    BasisEmbedding.matrix
        (EncodedPower.wordJointEmbedding (StageCtx caller noQuantum m ell width) width
          (context_wires caller noQuantum m ell width) Reference) *
      sourceWithReference
        (ShortDLP.CompiledMAU.Recycling.ControlKraus.phaseBlock (S := Qubits width)
          (feedbackScalar caller noQuantum m ell width inverse outputs position count bounded
            store))
        Reference := by
  have derived := ShortDLP.CompiledMAU.Recycling.NativeBranch.reference_intertwines _ _ _
    (word_feedbackAction_intertwines caller noQuantum m ell width inverse outputs position count
      bounded environment store) Reference
  simpa only [unitaryOperator_prodTensor_identity, EncodedPower.wordJointEmbedding,
    sourceWithReference_kronecker] using derived

lemma word_tail_matrix (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (position : Fin bits) (environment : model.Environment)
    (store : Store (StageCtx caller noQuantum m ell width))
    (outcome : Fin ((StageCtx caller noQuantum m ell width).quantumLayout.wire
      (control caller noQuantum m ell width)).dimension) (Reference : Register) :
    stageTailKraus caller noQuantum m ell width inverse outputs position environment Reference
        store outcome * BasisEmbedding.matrix (EncodedPower.wordJointEmbedding (StageCtx caller
          noQuantum m ell width) width (context_wires caller noQuantum m ell width)
          Reference) =
    BasisEmbedding.matrix (EncodedPower.wordJointEmbedding (StageCtx caller noQuantum m ell
      width) width (context_wires caller noQuantum m ell width) Reference) *
      (readoutSource (S := Qubits width)
        (placedOutcome (Physical.layout width).control (Physical.qubits width)
          (StageCtx caller noQuantum m ell width) (context_wires caller noQuantum m ell width)
            outcome)
        Reference * sourceWithReference
          (ShortDLP.CompiledMAU.Recycling.ControlKraus.phaseBlock (S := Qubits width)
            (feedbackScalar caller noQuantum m ell width inverse outputs position position.val
              le_rfl store)) Reference) := by
  let readout := krausOperator (oracles := .empty) (control caller noQuantum m ell width)
    (control_qubit caller noQuantum m ell width) environment.quantum outcome Reference
  let feedback : HilbertOperator ((StageCtx caller noQuantum m ell width).register.prod
    Reference) :=
    UnitaryOperator.prodTensor
      (feedbackAction caller noQuantum m ell width environment.quantum inverse outputs position
        position.val le_rfl store) (1 : UnitaryOperator Reference)
  let embedding := BasisEmbedding.matrix
    (EncodedPower.wordJointEmbedding (StageCtx caller noQuantum m ell width) width
      (context_wires caller noQuantum m ell width) Reference)
  let phase := sourceWithReference
    (ShortDLP.CompiledMAU.Recycling.ControlKraus.phaseBlock (S := Qubits width)
      (feedbackScalar caller noQuantum m ell width inverse outputs position position.val le_rfl
        store)) Reference
  have feedbackEq := word_feedbackAction_reference caller noQuantum m ell width inverse outputs
    position position.val le_rfl environment.quantum store Reference
  have readoutEq := word_readout_matrix caller noQuantum m ell width environment.quantum outcome
    Reference
  change (readout * feedback) * embedding = _
  calc
    _ = readout * (feedback * embedding) := Matrix.mul_assoc _ _ _
    _ = readout * (embedding * phase) := by rw [feedbackEq]
    _ = (readout * embedding) * phase := (Matrix.mul_assoc _ _ _).symm
    _ = _ := by rw [readoutEq, Matrix.mul_assoc]

lemma matrix_intertwines_ket {R S : Register} (embedding : S.Index ↪ R.Index)
    (native : HilbertOperator R) (source : HilbertOperator S)
    (same : native * BasisEmbedding.matrix embedding = BasisEmbedding.matrix embedding * source)
    (column : S.Index) :
    native.applyVec (NormalizedVector.ket (embedding column)).vec =
      ∑ index : S.Index, source index column • (NormalizedVector.ket (embedding index)).vec := by
  ext row
  rw [HilbertOperator.applyVec_ket]
  have equality := congrArg (fun matrix => matrix row column) same
  have leading : (native * BasisEmbedding.matrix embedding) row column =
      native row (embedding column) := by simp [Matrix.mul_apply, BasisEmbedding.matrix]
  rw [leading] at equality
  simpa [Matrix.mul_apply, BasisEmbedding.matrix, NormalizedVector.ket_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, ite_mul, eq_comm] using equality

lemma head_word_reference (environment : OracleModel.empty.Interpretation)
    (Reference : Register) :
    (UnitaryOperator.prodTensor
      ((single caller noQuantum m ell width Gate.HOp).matrix environment)
      (1 : UnitaryOperator Reference) :
        HilbertOperator ((StageCtx caller noQuantum m ell width).register.prod Reference)) *
      BasisEmbedding.matrix (EncodedPower.wordJointEmbedding (StageCtx caller noQuantum m ell
        width) width (context_wires caller noQuantum m ell width) Reference) =
    BasisEmbedding.matrix (EncodedPower.wordJointEmbedding (StageCtx caller noQuantum m ell
      width) width (context_wires caller noQuantum m ell width) Reference) *
      sourceWithReference
        (UnitaryOperator.prodTensor Gate.HOp (1 : UnitaryOperator (Qubits width)) :
          HilbertOperator ((Qubits 1).prod (Qubits width))) Reference := by
  have actual := ShortDLP.CompiledMAU.Recycling.NativeBranch.reference_intertwines _ _ _
    (head_word_intertwines caller noQuantum m ell width environment) Reference
  simpa only [unitaryOperator_prodTensor_identity, EncodedPower.wordJointEmbedding,
    sourceWithReference_kronecker] using actual

lemma head_word_ket (environment : OracleModel.empty.Interpretation) (Reference : Register)
    (bit : Fin 2) (input : Fin (2 ^ width)) (reference : Reference.Index) :
    (referenceLift Reference
      ((single caller noQuantum m ell width Gate.HOp).matrix environment :
        HilbertOperator (StageCtx caller noQuantum m ell width).register)).applyVec
      (NormalizedVector.ket (EncodedPower.wordJointEmbedding (StageCtx caller noQuantum m ell
        width) width (context_wires caller noQuantum m ell width) Reference
        ((bit, input), reference))).vec =
    Gate.HOp 0 bit • (NormalizedVector.ket
      (EncodedPower.wordJointEmbedding (StageCtx caller noQuantum m ell width) width
        (context_wires caller noQuantum m ell width) Reference ((0, input), reference))).vec +
    Gate.HOp 1 bit • (NormalizedVector.ket
      (EncodedPower.wordJointEmbedding (StageCtx caller noQuantum m ell width) width
        (context_wires caller noQuantum m ell width) Reference ((1, input), reference))).vec :=
    by
  rw [Scope.lift_unitary]
  have actual := matrix_intertwines_ket
    (R := (StageCtx caller noQuantum m ell width).register.prod Reference)
    (S := ((Qubits 1).prod (Qubits width)).prod Reference) _ _ _
    (head_word_reference caller noQuantum m ell width environment Reference)
    ((bit, input), reference)
  simpa [Register.prod, Register.prodIndexEquiv, sourceWithReference_kronecker,
    UnitaryOperator.unitaryOperator_prodTensor_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two, mul_ite, ite_mul] using actual

/-- A scalar phase on control is diagonal on the complete mathematical source label. -/
lemma phase_block_entry {S : Register} (phase : Complex)
    (row column : Fin 2 × S.Index) :
    ShortDLP.CompiledMAU.Recycling.ControlKraus.phaseBlock (S := S) phase row column =
      if row = column then (if column.1 = 0 then 1 else phase) else 0 := by
  by_cases same : row = column
  · subst row
    simp [ShortDLP.CompiledMAU.Recycling.ControlKraus.phaseBlock]
  · by_cases bits : row.1 = column.1
    · have words : row.2 ≠ column.2 := fun equal => same (Prod.ext bits equal)
      simp [ShortDLP.CompiledMAU.Recycling.ControlKraus.phaseBlock,
        bits, words, same]
    · simp [ShortDLP.CompiledMAU.Recycling.ControlKraus.phaseBlock, bits, same]

/-- Tensoring that diagonal source phase retains the exact arbitrary reference label. -/
lemma phase_reference_entry {S : Register} (phase : Complex) (Reference : Register)
    (row column : (Fin 2 × S.Index) × Reference.Index) :
    sourceWithReference
      (ShortDLP.CompiledMAU.Recycling.ControlKraus.phaseBlock (S := S) phase) Reference
        row column =
      if row = column then (if column.1.1 = 0 then 1 else phase) else 0 := by
  by_cases same : row = column
  · subst row
    simp [sourceWithReference, phase_block_entry]
  · by_cases sourceEqual : row.1 = column.1
    · have refDifferent : row.2 ≠ column.2 := fun equal => same (Prod.ext sourceEqual equal)
      simp [sourceWithReference, phase_block_entry,
        sourceEqual, refDifferent, same]
    · simp [sourceWithReference, phase_block_entry, sourceEqual, same]

lemma source_readout_phase_entry {S : Register} (phase : Complex) (outcome : Fin 2)
    (Reference : Register) (row column : (((Qubits 1).prod S).prod Reference).Index) :
    (readoutSource (S := S) outcome Reference * sourceWithReference
      (ShortDLP.CompiledMAU.Recycling.ControlKraus.phaseBlock (S := S) phase) Reference) row
        column =
    if row = ((0, column.1.2), column.2) then
      (if column.1.1 = 0 then 1 else phase) *
        (invSqrt2 * character outcome (finTwoEquiv column.1.1)) else 0 := by
  have diagonal := phase_reference_entry (S := S) phase Reference
  rw [Matrix.mul_apply]
  simp only [diagonal, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [readoutSource_entry]
  split_ifs <;> ring

lemma matrix_ket_of_single_entry {R S : Register} (embedding : S.Index ↪ R.Index)
    (native : HilbertOperator R) (source : HilbertOperator S)
    (same : native * BasisEmbedding.matrix embedding = BasisEmbedding.matrix embedding * source)
    (column next : S.Index) (weight : Complex)
    (entries : ∀ row, source row column = if row = next then weight else 0) :
    native.applyVec (NormalizedVector.ket (embedding column)).vec =
      weight • (NormalizedVector.ket (embedding next)).vec := by
  have actual := matrix_intertwines_ket embedding native source same column
  simpa only [entries, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    using actual

lemma tail_word_ket (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (position : Fin bits) (environment : model.Environment)
    (store : Store (StageCtx caller noQuantum m ell width))
    (outcome : Fin ((StageCtx caller noQuantum m ell width).quantumLayout.wire
      (control caller noQuantum m ell width)).dimension) (Reference : Register)
    (bit : Fin 2) (input : Fin (2 ^ width)) (reference : Reference.Index) :
    (stageTailKraus caller noQuantum m ell width inverse outputs position environment Reference
      store outcome).applyVec
      (NormalizedVector.ket (EncodedPower.wordJointEmbedding (StageCtx caller noQuantum m ell
        width) width (context_wires caller noQuantum m ell width) Reference
        ((bit, input), reference))).vec =
    ((if bit = 0 then 1 else feedbackScalar caller noQuantum m ell width inverse outputs position
      position.val le_rfl store) *
      (invSqrt2 * character
        (placedOutcome (Physical.layout width).control (Physical.qubits width)
          (StageCtx caller noQuantum m ell width) (context_wires caller noQuantum m ell width)
            outcome)
        (finTwoEquiv bit))) •
      (NormalizedVector.ket (EncodedPower.wordJointEmbedding (StageCtx caller noQuantum m ell
        width) width (context_wires caller noQuantum m ell width) Reference
        ((0, input), reference))).vec := by
  exact matrix_ket_of_single_entry
    (R := (StageCtx caller noQuantum m ell width).register.prod Reference)
    (S := ((Qubits 1).prod (Qubits width)).prod Reference) _ _ _
    (word_tail_matrix caller noQuantum m ell width inverse outputs position environment store
      outcome Reference) ((bit, input), reference) ((0, input), reference) _
    (fun row => source_readout_phase_entry _ _ Reference row ((bit, input), reference))

lemma two_branch_chain {R : Register} {head middle tail : HilbertOperator R}
    {initial beforeZero beforeOne afterZero afterOne finalZero finalOne : HilbertVector R}
    {firstZero firstOne common lastZero lastOne : Complex}
    (headAction : head.applyVec initial = firstZero • beforeZero + firstOne • beforeOne)
    (middleZero : middle.applyVec beforeZero = common • afterZero)
    (middleOne : middle.applyVec beforeOne = common • afterOne)
    (tailZero : tail.applyVec afterZero = lastZero • finalZero)
    (tailOne : tail.applyVec afterOne = lastOne • finalOne) :
    HilbertOperator.applyVec (R := R) ((tail * middle) * head) initial =
      ((firstZero * common) * lastZero) • finalZero +
        ((firstOne * common) * lastOne) • finalOne := by
  rw [HilbertOperator.mul_applyVec, headAction, HilbertOperator.mul_applyVec,
    HilbertOperator.applyVec_add, HilbertOperator.applyVec_smul,
    HilbertOperator.applyVec_smul, middleZero, middleOne,
    HilbertOperator.applyVec_add, HilbertOperator.applyVec_smul,
    HilbertOperator.applyVec_smul, HilbertOperator.applyVec_smul,
    HilbertOperator.applyVec_smul, tailZero, tailOne]
  simp only [smul_smul, mul_assoc]

lemma stage_chain (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
    (position : Fin bits) (environment : model.Environment)
    (store : Store (StageCtx caller noQuantum m ell width))
    (outcome : Fin ((StageCtx caller noQuantum m ell width).quantumLayout.wire
      (control caller noQuantum m ell width)).dimension)
    (middle : HilbertOperator (StageCtx caller noQuantum m ell width).register)
    (common : Complex) (Reference : Register)
    (initial : Fin 2) (input : Fin (2 ^ width)) (reference : Reference.Index)
    (output : Fin 2 → Fin (2 ^ width))
    (middleAction : ∀ bit : Fin 2,
      (referenceLift Reference middle).applyVec
        (NormalizedVector.ket (EncodedPower.wordJointEmbedding (StageCtx caller noQuantum m ell
          width) width (context_wires caller noQuantum m ell width) Reference
          ((bit, input), reference))).vec =
      common • (NormalizedVector.ket (EncodedPower.wordJointEmbedding (StageCtx caller noQuantum
        m ell width) width (context_wires caller noQuantum m ell width) Reference
        ((bit, output bit), reference))).vec) :
    HilbertOperator.applyVec
      (R := (StageCtx caller noQuantum m ell width).register.prod Reference)
      (referenceLift Reference
        ((tailOperator caller noQuantum m ell width inverse outputs position environment
            store outcome * middle) *
          ((single caller noQuantum m ell width Gate.HOp).matrix environment.quantum :
            HilbertOperator (StageCtx caller noQuantum m ell width).register)))
      (NormalizedVector.ket (EncodedPower.wordJointEmbedding (StageCtx caller noQuantum m ell
        width) width (context_wires caller noQuantum m ell width) Reference
        ((initial, input), reference))).vec =
      ∑ bit : Fin 2, ((Gate.HOp bit initial * common) *
        ((if bit = 0 then 1 else feedbackScalar caller noQuantum m ell width inverse outputs
          position position.val le_rfl store) *
          (invSqrt2 * character
            (placedOutcome (Physical.layout width).control (Physical.qubits width)
              (StageCtx caller noQuantum m ell width) (context_wires caller noQuantum m ell width)
              outcome) (finTwoEquiv bit)))) •
        (NormalizedVector.ket (EncodedPower.wordJointEmbedding (StageCtx caller noQuantum m ell
          width) width (context_wires caller noQuantum m ell width) Reference
          ((0, output bit), reference))).vec := by
  have chained := two_branch_chain
    (R := (StageCtx caller noQuantum m ell width).register.prod Reference)
    (head_word_ket caller noQuantum m ell width environment.quantum Reference initial
      input reference)
    (middleAction 0) (middleAction 1)
    (tail_word_ket caller noQuantum m ell width inverse outputs position environment
      store outcome Reference 0 (output 0) reference)
    (tail_word_ket caller noQuantum m ell width inverse outputs position environment
      store outcome Reference 1 (output 1) reference)
  rw [Execution.referenceLift_mul, Execution.referenceLift_mul, tail_reference]
  simpa only [Fin.sum_univ_two] using chained


end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage
