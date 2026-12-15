/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Save.Sparse
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Save.Inactive
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Clean
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Placement.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Placement.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports
import all QuantumAlg.Components.Encoded.BitGates.Word.PhaseCorrection.Controlled
import all QuantumAlg.Primitives.MeasuredUncompute.Character
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Resources
import all QuantumAlg.Core.Base.Tensor.Certified

/-!
# Actual sparse recomputation and complete-capacity controlled phase

The same physically certified original control selects the native compute and
its inactive full-word correction. Compute uses Work2, zero Y and original A.
Its literal adjoint restores the entire original frame. Only an active source
needs to be canonical; inactive complete A and all unselected values may be dirty.
The explicit outcome describes a native branch operator. Paid stored feedback
uses this fixed compute and fixed per-bit phase arms, rather than a mask-to-Circuit
loader. Equality between the resulting character word and an earlier original Y
is an enclosing arithmetic-caller obligation.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Phase.Sparse

noncomputable section

open QuantumAlg.EncodedBit
open scoped BigOperators

/-- The original second payload is source, complete Y is target, and original A is multiplier. -/
def ports : PortAssignment where
  source := .work2
  target := .numerator
  multiplier := .work1
  source_target := by decide
  source_multiplier := by decide
  target_multiplier := by decide

/-- The same three actual arithmetic flag positions retain their real clean-input contract. -/
abbrev FlagsClean {capacity : Nat} : Frame.Raw capacity → Prop := Save.Sparse.FlagsClean

/-- A complete original numerical payload, preserving every actual capacity bit. -/
def word (capacity : Nat) (port : WordPort) : EncodedBit.Word (Frame.encoding capacity) capacity :=
  ⟨port.bit capacity⟩

/-- The canonical full physical Frame ket, with no complementary value discarded. -/
def ket {capacity : Nat} (state : Frame.Raw capacity) :
    NormalizedVector (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum.register :=
  NormalizedVector.ket
    ((QubitLayout.canonical _).basisEquiv.symm ((Frame.encoding capacity).encode state))

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (control : EncodedBit (Frame.encoding capacity))
  (outside : control.wire ∉ Set.range (Placement.subsystem within ports).wires)

/-- Original low-field Work2, read by the already implemented native sparse kernel. -/
def source (state : Frame.Raw capacity) : Arithmetic.Sparse.Word params :=
  Save.Sparse.source params state

/-- Original low-field A is read quantumly as the retained multiplier. -/
def multiplier (state : Frame.Raw capacity) : Arithmetic.Sparse.Word params :=
  WordPort.work1.fieldValue (Arithmetic.Sparse.width params) state

/-- The actual original control lens inside the complete retained subsystem. -/
def savedControl {fieldWidth capacity : Nat} (placement : fieldWidth ≤ capacity)
    (control : EncodedBit (Frame.encoding capacity))
    (outside : control.wire ∉ Set.range (Placement.subsystem placement ports).wires) :
    EncodedBit (Placement.restEncoding placement ports) :=
  Placement.retainedPort placement ports control outside

/-- The selected saved lens names the same original physical wire, not just an equal value. -/
lemma savedControl_wire {fieldWidth capacity : Nat} (placement : fieldWidth ≤ capacity)
    (control : EncodedBit (Frame.encoding capacity))
    (outside : control.wire ∉ Set.range (Placement.subsystem placement ports).wires) :
    Placement.completeWires placement ports
        (Placement.restBit placement ports (savedControl placement control outside).wire).wire =
      control.wire :=
  Placement.retainedPort_physical placement ports control outside

lemma savedControl_get {fieldWidth capacity : Nat} (placement : fieldWidth ≤ capacity)
    (control : EncodedBit (Frame.encoding capacity))
    (outside : control.wire ∉ Set.range (Placement.subsystem placement ports).wires)
    (state : Frame.Raw capacity) :
    (savedControl placement control outside).get
      ((Placement.layout placement ports).grouping state).2.2 = control.get state :=
  Placement.retainedPort_get placement ports control outside state

/-- One fixed native sparse compute on the true original source, target, multiplier and control. -/
def compute : Native.SparseClean.Circuit capacity :=
  Native.SparseClean.program params within ports odd
    (savedControl within control outside) .retained

/-- The complete raw action of the same actual placed sparse body. -/
def computeStep : Frame.Raw capacity → Frame.Raw capacity :=
  Native.SparseClean.step params within ports odd
    (savedControl within control outside) .retained

lemma compute_apply (environment : OracleModel.empty.Interpretation)
    (state : Frame.Raw capacity) :
    (compute params within odd control outside).applyNormalized environment (ket state) =
      ket (computeStep params within odd control outside state) :=
  (Native.SparseClean.realizes params within ports odd
    (savedControl within control outside) .retained environment).apply_encoded_ket state

private lemma lowWord_zero (width capacity : Nat) :
    Frame.Field.lowWord width (0 : Fin (2 ^ capacity)) = 0 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  rw [Frame.Field.lowWord_testBit]
  simp only [Fin.val_zero, Nat.zero_testBit]

/-- Actual complete Y zero and the three real flag lenses supply the existing native contract. -/
lemma input_grouping (state : Frame.Raw capacity) (clean : Frame.numerator state = 0)
    (flags : FlagsClean state) :
    (Placement.layout within ports).grouping state =
      ((((source params state, Arithmetic.Sparse.Horner.zeroWord params), false),
        (false, false)), ((Placement.layout within ports).grouping state).2) := by
  have target := Placement.grouping_target within ports state
  change ((Placement.layout within ports).grouping state).1.1.1.2 =
    Frame.Field.lowWord (Arithmetic.Sparse.width params) (Frame.numerator state) at target
  rw [clean, lowWord_zero] at target
  have reduction := Placement.arithmeticFlagPort_get within ports ⟨0, by decide⟩ state
  have latch := Placement.arithmeticFlagPort_get within ports ⟨1, by decide⟩ state
  have lowering := Placement.arithmeticFlagPort_get within ports ⟨2, by decide⟩ state
  change ((Placement.layout within ports).grouping state).1.1.2 =
    (arithmeticFlag capacity ⟨0, by decide⟩).get state at reduction
  change ((Placement.layout within ports).grouping state).1.2.1 =
    (arithmeticFlag capacity ⟨1, by decide⟩).get state at latch
  change ((Placement.layout within ports).grouping state).1.2.2 =
    (arithmeticFlag capacity ⟨2, by decide⟩).get state at lowering
  rw [flags] at reduction latch lowering
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · exact Placement.grouping_source within ports state
        · exact target
      · exact reduction
    · exact Prod.ext latch lowering
  · rfl

private lemma multiplier_read (state : Frame.Raw capacity) :
    (Native.SparseClean.quantumMultiplier params within ports .retained).value
        (source params state) ((Placement.layout within ports).grouping state).2 =
      multiplier params state :=
  Placement.grouping_multiplier within ports state

private lemma control_read (state : Frame.Raw capacity) :
    (Native.SparseClean.outerBit params within ports
      (savedControl within control outside)).get
        ((Placement.layout within ports).grouping state).2 = control.get state :=
  savedControl_get within control outside state

lemma compute_grouped_active (state : Frame.Raw capacity) (clean : Frame.numerator state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : control.get state = true) :
    (Placement.layout within ports).grouping
        (computeStep params within odd control outside state) =
      ((((source params state, Arithmetic.Sparse.Horner.productWord params
        (source params state) (multiplier params state) true), false), (false, false)),
        ((Placement.layout within ports).grouping state).2) := by
  have actual := Native.SparseClean.grouped_product params within ports odd
    (savedControl within control outside) .retained state (source params state) canonical
    ((Placement.layout within ports).grouping state).2
    (input_grouping params within state clean flags)
  rw [multiplier_read, control_read, selected] at actual
  exact actual

/-- The original broad disabled law accepts arbitrary complete A and noncanonical source. -/
lemma compute_inactive (state : Frame.Raw capacity) (clean : Frame.numerator state = 0)
    (flags : FlagsClean state) (disabled : control.get state = false) :
    computeStep params within odd control outside state = state := by
  apply Native.SparseClean.inactive params within ports odd
    (savedControl within control outside) .retained state (source params state)
    ((Placement.layout within ports).grouping state).2
    (input_grouping params within state clean flags)
  exact (control_read params within control outside state).trans disabled

/-- Embed the genuine field product in the existing complete Y payload, without adding a wire. -/
def extendedProduct (state : Frame.Raw capacity) : Fin (2 ^ capacity) :=
  ⟨(Arithmetic.Sparse.Horner.productWord params (source params state)
      (multiplier params state) true).val,
    (Arithmetic.Sparse.Horner.productWord params (source params state)
      (multiplier params state) true).isLt.trans_le (Nat.pow_le_pow_right (by decide) within)⟩

/-- Genuine complete Y zero and the native body's actual retained wires establish high Y zero. -/
lemma compute_high_zero (state : Frame.Raw capacity) (clean : Frame.numerator state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (index : Fin capacity) (above : Arithmetic.Sparse.width params ≤ index.val) :
    (Frame.numerator (computeStep params within odd control outside state)).val.testBit index.val =
      false := by
  have actual := Native.SparseClean.preserves_outside params within ports odd
    (savedControl within control outside) .retained state (source params state) canonical
    ((Placement.layout within ports).grouping state).2
    (input_grouping params within state clean flags)
    (Frame.numeratorBit capacity index)
    (Placement.high_payload_outside within ports .numerator index above)
  rw [Frame.numeratorBit_get, Frame.numeratorBit_get, clean] at actual
  exact actual.trans (Nat.zero_testBit index.val)

/-- Every actual capacity bit of selected Y is the correct zero-extended native product. -/
lemma compute_active_full (state : Frame.Raw capacity) (clean : Frame.numerator state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : control.get state = true) :
    Frame.numerator (computeStep params within odd control outside state) =
      extendedProduct params within state := by
  have grouped := compute_grouped_active params within odd control outside
    state clean flags canonical selected
  have target := congrArg (fun data : Placement.Data within ports => data.1.1.1.2) grouped
  rw [Placement.grouping_target] at target
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  by_cases low : index.val < Arithmetic.Sparse.width params
  · have reading := congrArg (fun value : Arithmetic.Sparse.Word params =>
      value.val.testBit index.val) target
    exact (Frame.Field.lowWord_testBit (Arithmetic.Sparse.width params)
      (Frame.numerator (computeStep params within odd control outside state))
        ⟨index.val, low⟩).symm.trans reading
  · exact (compute_high_zero params within odd control outside
      state clean flags canonical index (by omega)).trans
      (Nat.testBit_eq_false_of_lt ((Arithmetic.Sparse.Horner.productWord params
        (source params state) (multiplier params state) true).isLt.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- The exact full Y value used by the compute phase, including the disabled zero target. -/
def computedWord (state : Frame.Raw capacity) : Fin (2 ^ capacity) :=
  if control.get state then extendedProduct params within state else 0

/-- The complete character uses the active product or arbitrary original full A. -/
def savedWord (state : Frame.Raw capacity) : Fin (2 ^ capacity) :=
  if control.get state then extendedProduct params within state else Frame.work1 state

lemma compute_numerator (state : Frame.Raw capacity) (clean : Frame.numerator state = 0)
    (flags : FlagsClean state)
    (admitted : control.get state = true →
      Arithmetic.Sparse.Canonical params (source params state)) :
    Frame.numerator (computeStep params within odd control outside state) =
      computedWord params within control state := by
  cases selected : control.get state with
  | false =>
      rw [compute_inactive params within odd control outside state clean flags selected, clean]
      simp only [computedWord, selected, Bool.false_eq_true, ite_false]
  | true =>
      simpa only [computedWord, selected, ite_true] using
        compute_active_full params within odd control outside state clean flags
          (admitted selected) selected

/-- Literal full-capacity Z gates for this explicit native branch outcome. -/
def correction (outcome : Fin (2 ^ capacity)) : Native.SparseClean.Circuit capacity :=
  Word.PhaseCorrection.program (QubitLayout.canonical _) .empty (word capacity .numerator)
    (fun index => outcome.val.testBit index.val)

/-- The same compute is run, corrected on full Y, and undone by its literal native adjoint. -/
def recomputedProgram (outcome : Fin (2 ^ capacity)) : Native.SparseClean.Circuit capacity :=
  (compute params within odd control outside).seq
    ((correction outcome).seq
      ((compute params within odd control outside).dagger
        (AlgorithmGate.oracleFreeAdjoints .empty)))

variable (separate : ∀ index : Fin capacity,
  control.wire ≠ (Frame.work1Bit capacity index).wire)

/-- Original zero-control correction on all saved-A bits, including arbitrary high bits. -/
def inactiveProgram (outcome : Fin (2 ^ capacity)) : Native.SparseClean.Circuit capacity :=
  Word.PhaseCorrection.Controlled.program (QubitLayout.canonical _) .empty control
    (word capacity .work1) separate false (fun index => outcome.val.testBit index.val)

/-- Actual recompute/Z/adjoint followed by the original full-word zero-control correction. -/
def program (outcome : Fin (2 ^ capacity)) : Native.SparseClean.Circuit capacity :=
  (recomputedProgram params within odd control outside outcome).seq
    (inactiveProgram control separate outcome)

private lemma conjugated_phase {count : Nat} {layout : QuantumLayout count}
    (body phase : UnitaryCircuit AlgorithmGate.model .empty layout)
    (environment : OracleModel.empty.Interpretation)
    (initial computed : NormalizedVector layout.register) (coefficient : ℂ)
    (forward : body.applyNormalized environment initial = computed)
    (action : phase.applyVec environment computed.vec = coefficient • computed.vec) :
    (body.seq (phase.seq (body.dagger (AlgorithmGate.oracleFreeAdjoints .empty)))).applyVec
        environment initial.vec = coefficient • initial.vec := by
  have inverse : ((body.dagger (AlgorithmGate.oracleFreeAdjoints .empty)).matrix environment) =
      (body.matrix environment)⁻¹ := by
    rw [UnitaryCircuit.dagger_matrix,
      Subsingleton.elim ((AlgorithmGate.oracleFreeAdjoints .empty).interpretation environment)
        environment]
    exact Unitary.star_eq_inv _
  have backward := (congrArg
    ((body.dagger (AlgorithmGate.oracleFreeAdjoints .empty)).applyNormalized environment)
      forward).symm.trans
    (UnitaryCircuit.Realizes.dagger_applyNormalized_applyNormalized body _ inverse initial)
  have forwardVec : body.applyVec environment initial.vec = computed.vec :=
    congrArg NormalizedVector.vec forward
  have backwardVec : (body.dagger (AlgorithmGate.oracleFreeAdjoints .empty)).applyVec
      environment computed.vec = initial.vec := congrArg NormalizedVector.vec backward
  rw [UnitaryCircuit.applyVec_seq, forwardVec, UnitaryCircuit.applyVec_seq, action,
    UnitaryCircuit.applyVec_smul, backwardVec]

lemma recomputedProgram_applyVec (environment : OracleModel.empty.Interpretation)
    (state : Frame.Raw capacity) (outcome : Fin (2 ^ capacity))
    (clean : Frame.numerator state = 0) (flags : FlagsClean state)
    (admitted : control.get state = true →
      Arithmetic.Sparse.Canonical params (source params state)) :
    (recomputedProgram params within odd control outside outcome).applyVec environment
        (ket state).vec =
      WalshHadamard.walshSign outcome (computedWord params within control state) •
        (ket state).vec := by
  apply conjugated_phase _ _ environment _ _ _
    (compute_apply params within odd control outside environment state)
  have actual := Word.PhaseCorrection.phaseCorrection_sequence_ket
    (environment := environment) (QubitLayout.canonical _) .empty (word capacity .numerator)
    (Word.PhaseCorrection.selected fun index => outcome.val.testBit index.val)
    (computeStep params within odd control outside state)
  have character := MeasuredUncompute.measuredCorrection_sign_walsh
    (word capacity .numerator) (computeStep params within odd control outside state)
    (computedWord params within control state) outcome (fun index =>
      (Frame.numeratorBit_get capacity index _).trans
        (congrArg (fun value : Fin (2 ^ capacity) => value.val.testBit index.val)
          (compute_numerator params within odd control outside state clean flags admitted)))
  exact actual.trans (congrArg (fun coefficient : ℂ => coefficient •
    (ket (computeStep params within odd control outside state)).vec) character)

lemma inactiveProgram_applyVec (environment : OracleModel.empty.Interpretation)
    (state : Frame.Raw capacity) (outcome : Fin (2 ^ capacity)) :
    (inactiveProgram control separate outcome).applyVec environment (ket state).vec =
      (if control.get state = false then
        WalshHadamard.walshSign outcome (Frame.work1 state) else 1) • (ket state).vec := by
  have actual := Word.PhaseCorrection.Controlled.controlledPhaseCorrection_sequence_ket
    (environment := environment) (QubitLayout.canonical _) .empty control
    (word capacity .work1) separate false
    (Word.PhaseCorrection.selected fun index => outcome.val.testBit index.val) state
  have character := MeasuredUncompute.measuredCorrection_sign_walsh
    (word capacity .work1) state (Frame.work1 state) outcome
    (fun index => Frame.work1Bit_get capacity index state)
  rw [character] at actual
  exact actual

private lemma combined_character (state : Frame.Raw capacity) (outcome : Fin (2 ^ capacity)) :
    WalshHadamard.walshSign outcome (computedWord params within control state) *
      (if control.get state = false then
        WalshHadamard.walshSign outcome (Frame.work1 state) else 1) =
      WalshHadamard.walshSign outcome (savedWord params within control state) := by
  cases selected : control.get state <;>
    simp only [computedWord, savedWord, selected, Bool.false_eq_true, Bool.true_eq_false,
      ite_false, ite_true, WalshHadamard.walshSign_zero_right, one_mul, mul_one]

/-- All physical input labels return with the active-product or inactive-full-A character. -/
lemma program_applyVec (environment : OracleModel.empty.Interpretation)
    (state : Frame.Raw capacity) (outcome : Fin (2 ^ capacity))
    (clean : Frame.numerator state = 0) (flags : FlagsClean state)
    (admitted : control.get state = true →
      Arithmetic.Sparse.Canonical params (source params state)) :
    (program params within odd control outside separate outcome).applyVec environment
        (ket state).vec =
      WalshHadamard.walshSign outcome (savedWord params within control state) •
        (ket state).vec := by
  rw [program, UnitaryCircuit.applyVec_seq,
    recomputedProgram_applyVec params within odd control outside environment state outcome
      clean flags admitted, UnitaryCircuit.applyVec_smul,
    inactiveProgram_applyVec control separate environment state outcome, smul_smul,
    combined_character]

/-- The actual original N system is outside the selected native subsystem for every capacity. -/
lemma normal_outside {fieldWidth capacity : Nat} (placement : fieldWidth ≤ capacity) :
    (Frame.normalBit capacity).wire ∉
      Set.range (Placement.subsystem placement ports).wires :=
  Placement.suffix_outside placement ports (Frame.normalBit capacity)
    (by rw [Frame.normalBit_wire]; omega)

/-- The original N system is physically separate from every complete saved-A position. -/
lemma normal_separate (index : Fin capacity) :
    (Frame.normalBit capacity).wire ≠ (Frame.work1Bit capacity index).wire :=
  Save.Inactive.normal_word_ne capacity .work1 index

/-- Normal control directly specializes the same generic physical compute, without another path. -/
lemma normal_compute :
    compute params within odd (Frame.normalBit capacity) (normal_outside within) =
      Native.SparseClean.program params within ports odd
        (Placement.savedNormal within ports) .retained := rfl

/-- The same three-stage physical phase with the original N system as a direct instance. -/
def normalProgram (outcome : Fin (2 ^ capacity)) : Native.SparseClean.Circuit capacity :=
  program params within odd (Frame.normalBit capacity) (normal_outside within)
    (normal_separate (capacity := capacity)) outcome

private lemma reference_ket {count : Nat} {layout : QuantumLayout count}
    (body : UnitaryCircuit AlgorithmGate.model .empty layout)
    (environment : OracleModel.empty.Interpretation) (state : layout.register.Index)
    (coefficient : ℂ)
    (action : body.applyVec environment (NormalizedVector.ket state).vec =
      coefficient • (NormalizedVector.ket state).vec)
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor (body.matrix environment) (1 : UnitaryOperator Reference) :
        HilbertOperator (layout.register.prod Reference))
      (NormalizedVector.ket (R := layout.register.prod Reference) (state, reference)).vec =
        coefficient •
          (NormalizedVector.ket (R := layout.register.prod Reference) (state, reference)).vec := by
  change UnitaryOperator.applyVec (body.matrix environment) _ = _ at action
  change (UnitaryOperator.prodTensor (body.matrix environment)
    (1 : UnitaryOperator Reference)).applyVec _ = _
  rw [← HilbertVector.prodTensor_ket, UnitaryOperator.prodTensor_applyVec_prodTensor,
    action, UnitaryOperator.one_applyVec]
  ext index
  simp only [HilbertVector.prodTensor_apply, PiLp.smul_apply, smul_eq_mul]
  exact mul_assoc _ _ _

/-- Arbitrary full-frame families and external Reference retain the same relative characters. -/
lemma program_reference (environment : OracleModel.empty.Interpretation)
    (outcome : Fin (2 ^ capacity)) {Reference : Register} {Index : Type} [Fintype Index]
    (states : Index → Frame.Raw capacity)
    (clean : ∀ index, Frame.numerator (states index) = 0)
    (flags : ∀ index, FlagsClean (states index))
    (admitted : ∀ index, control.get (states index) = true →
      Arithmetic.Sparse.Canonical params (source params (states index)))
    (reference : Index → Reference.Index) (amplitude : Index → ℂ) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        ((program params within odd control outside separate outcome).matrix environment)
          (1 : UnitaryOperator Reference))
      (∑ index, amplitude index • (NormalizedVector.ket
        (R := (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum.register.prod
          Reference)
        ((QubitLayout.canonical _).basisEquiv.symm ((Frame.encoding capacity).encode
          (states index)), reference index)).vec) =
      ∑ index, (amplitude index * WalshHadamard.walshSign outcome
        (savedWord params within control (states index))) • (NormalizedVector.ket
          (R := (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum.register.prod
            Reference)
          ((QubitLayout.canonical _).basisEquiv.symm ((Frame.encoding capacity).encode
            (states index)), reference index)).vec := by
  rw [HilbertOperator.applyVec_sum]
  apply Finset.sum_congr rfl
  intro index _
  rw [HilbertOperator.applyVec_smul]
  have action := reference_ket (program params within odd control outside separate outcome)
    environment _ _ (program_applyVec params within odd control outside separate environment
      (states index) outcome (clean index) (flags index) (admitted index)) (reference index)
  exact (congrArg (fun vector => amplitude index • vector) action).trans (smul_smul _ _ _)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Phase.Sparse
