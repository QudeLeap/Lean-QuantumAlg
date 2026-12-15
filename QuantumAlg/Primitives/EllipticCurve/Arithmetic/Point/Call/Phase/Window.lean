/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Enable
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Sparse
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute
import all QuantumAlg.Components.Encoded.BitGates.Realization
import all QuantumAlg.Core.Base.UnitaryCircuit.NativeWord

/-!
# Native sparse point phase on the complete actual Window bank

Only the fixed native compute is placed on the real point prefix. Complete
words and the same original control have actual Window lenses before the
existing recomputation/correction schedules are instantiated. Address and the
real selector deficit remain arbitrary retained quantum systems. This is the
general-addition arithmetic phase, not a complete quantum group law. Actual
runtime backend workspace and the original-Y inverse relation remain separate.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Phase.Window

noncomputable section

open QuantumAlg.EncodedBit
open scoped BigOperators

/-- The actual address and real selector-deficit suffix of the existing Window bank. -/
def suffixEncoding (capacity : Nat) :=
  BinaryLabelEncoding.prod Point.Window.addressEncoding (Point.Window.extraEncoding capacity)

/-- Every complete capacity word uses its same original point systems in the actual Window. -/
def word (capacity : Nat) (port : WordPort) :
    EncodedBit.Word (Point.Window.encoding capacity) capacity :=
  ⟨fun index => Point.Window.pointBit capacity (port.bit capacity index)⟩

/-- The supplied original point control is lifted as the same actual physical bit. -/
def control {capacity : Nat} (bit : EncodedBit (Frame.encoding capacity)) :
    EncodedBit (Point.Window.encoding capacity) := Point.Window.pointBit capacity bit

lemma word_get (capacity : Nat) (port : WordPort) (index : Fin capacity)
    (state : Point.Window.Raw capacity) :
    ((word capacity port).bit index).get state =
      (port.value state.1).val.testBit index.val := by
  change (Point.Window.pointBit capacity (port.bit capacity index)).get state = _
  rw [Point.Window.pointBit_get, WordPort.bit_get]

lemma control_get {capacity : Nat} (bit : EncodedBit (Frame.encoding capacity))
    (state : Point.Window.Raw capacity) : (control bit).get state = bit.get state.1 := rfl

/-- Original full-word wire separation remains actual full-Window wire separation. -/
lemma control_word_ne {capacity : Nat} (bit : EncodedBit (Frame.encoding capacity))
    (separate : ∀ index : Fin capacity, bit.wire ≠ (Frame.work1Bit capacity index).wire)
    (index : Fin capacity) :
    (control bit).wire ≠ ((word capacity .work1).bit index).wire := by
  intro same
  apply separate index
  apply Fin.ext
  exact congrArg (fun wire : Fin (Point.Window.encoding capacity).width => wire.val) same

/-- The actual enable system, rather than N, is a direct complete-lens instance. -/
lemma enable_control (capacity : Nat) (positive : 0 < capacity) :
    control (Enable.flag capacity positive) = Point.Window.Enable.outputBit capacity :=
  Enable.window_flag capacity positive

/-- The complete existing bank ket includes arbitrary address and deficit values. -/
def ket {capacity : Nat} (state : Point.Window.Raw capacity) :
    NormalizedVector
      (QubitLayout.canonical (Point.Window.encoding capacity).width).toQuantum.register :=
  NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
    ((Point.Window.encoding capacity).encode state))

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (bit : EncodedBit (Frame.encoding capacity))
  (outside : bit.wire ∉ Set.range (Placement.subsystem within Sparse.ports).wires)

/-- Place the same already fixed native compute before constructing any paid ambient code. -/
def compute := Point.Window.suffixProgram capacity (Sparse.compute params within odd bit outside)

/-- The actual native action changes the point frame and retains the entire existing suffix. -/
def computeStep (state : Point.Window.Raw capacity) : Point.Window.Raw capacity :=
  (Sparse.computeStep params within odd bit outside state.1, state.2)

/-- The true placed unitary realizes the same update with the complete address/deficit retained. -/
lemma compute_realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (Point.Window.encoding capacity)
      (compute params within odd bit outside) environment
      (computeStep params within odd bit outside) := by
  have original := Native.SparseClean.realizes params within Sparse.ports odd
    (Sparse.savedControl within bit outside) .retained environment
  exact original.onBinaryPrefix (right := suffixEncoding capacity)

/-- The fixed native prefix keeps the complete token/query and ordered physical argument word. -/
lemma compute_nativeWord :
    (compute params within odd bit outside).nativeWord =
      (Sparse.compute params within odd bit outside).nativeWord := rfl

variable (separate : ∀ index : Fin capacity,
  bit.wire ≠ (Frame.work1Bit capacity index).wire)

/-- The public recomputation schedule uses the already placed actual compute and full target
word. -/
def recomputedProgram (outcome : Fin (2 ^ capacity)) :=
  MeasuredUncompute.Recompute.program (QubitLayout.canonical _)
    (compute params within odd bit outside) (word capacity .numerator)
      (fun index => outcome.val.testBit index.val)

/-- Actual full-capacity inactive H-CNOT-H correction with both literal outer X gates. -/
def inactiveProgram (outcome : Fin (2 ^ capacity)) :=
  Word.PhaseCorrection.Controlled.program (QubitLayout.canonical _) .empty (control bit)
    (word capacity .work1) (control_word_ne bit separate) false
      (fun index => outcome.val.testBit index.val)

/-- One native-first Window phase, with the same compute and literal dagger in the existing
schedule. -/
def program (outcome : Fin (2 ^ capacity)) :=
  (recomputedProgram params within odd bit outside outcome).seq
    (inactiveProgram bit separate outcome)

private lemma phase_sequence_nativeWord (port : WordPort) (indices : List (Fin capacity)) :
    (Word.PhaseCorrection.sequence (QubitLayout.canonical _) .empty
      (word capacity port) indices).nativeWord =
      (Word.PhaseCorrection.sequence (QubitLayout.canonical _) .empty
        (Sparse.word capacity port) indices).nativeWord := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
      change (((word capacity port).bit index).pauliZ
          (QubitLayout.canonical _) .empty).nativeWord ++
          (Word.PhaseCorrection.sequence (QubitLayout.canonical _) .empty
            (word capacity port) rest).nativeWord =
        (((Sparse.word capacity port).bit index).pauliZ
          (QubitLayout.canonical _) .empty).nativeWord ++
          (Word.PhaseCorrection.sequence (QubitLayout.canonical _) .empty
            (Sparse.word capacity port) rest).nativeWord
      rw [ih]
      rfl

private lemma positive_sequence_nativeWord (indices : List (Fin capacity)) :
    (Word.PhaseCorrection.Controlled.positiveSequence (QubitLayout.canonical _) .empty
      (control bit) (word capacity .work1) (control_word_ne bit separate) indices).nativeWord =
      (Word.PhaseCorrection.Controlled.positiveSequence (QubitLayout.canonical _) .empty
        bit (Sparse.word capacity .work1) separate indices).nativeWord := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
      change ((control bit).controlledZ (QubitLayout.canonical _) .empty
          ((word capacity .work1).bit index) (control_word_ne bit separate index)).nativeWord ++
          (Word.PhaseCorrection.Controlled.positiveSequence (QubitLayout.canonical _) .empty
            (control bit) (word capacity .work1) (control_word_ne bit separate) rest).nativeWord =
        (bit.controlledZ (QubitLayout.canonical _) .empty
          ((Sparse.word capacity .work1).bit index) (separate index)).nativeWord ++
          (Word.PhaseCorrection.Controlled.positiveSequence (QubitLayout.canonical _) .empty
            bit (Sparse.word capacity .work1) separate rest).nativeWord
      rw [ih]
      rfl

private lemma inactiveProgram_nativeWord (outcome : Fin (2 ^ capacity)) :
    (inactiveProgram bit separate outcome).nativeWord =
      (Sparse.inactiveProgram bit separate outcome).nativeWord := by
  change
    (((GateSpec.x (control bit)).program (QubitLayout.canonical _) .empty).nativeWord ++
      (Word.PhaseCorrection.Controlled.positiveSequence (QubitLayout.canonical _) .empty
        (control bit) (word capacity .work1) (control_word_ne bit separate)
        (Word.PhaseCorrection.selected fun index => outcome.val.testBit index.val)).nativeWord) ++
      ((GateSpec.x (control bit)).program (QubitLayout.canonical _) .empty).nativeWord =
    (((GateSpec.x bit).program (QubitLayout.canonical _) .empty).nativeWord ++
      (Word.PhaseCorrection.Controlled.positiveSequence (QubitLayout.canonical _) .empty
        bit (Sparse.word capacity .work1) separate
        (Word.PhaseCorrection.selected fun index => outcome.val.testBit index.val)).nativeWord) ++
      ((GateSpec.x bit).program (QubitLayout.canonical _) .empty).nativeWord
  rw [positive_sequence_nativeWord]
  rfl

/-- Complete token/query identities and ordered physical arguments survive full-bank placement. -/
lemma program_nativeWord (outcome : Fin (2 ^ capacity)) :
    (program params within odd bit outside separate outcome).nativeWord =
      (Sparse.program params within odd bit outside separate outcome).nativeWord := by
  change
    ((compute params within odd bit outside).nativeWord ++
      ((Word.PhaseCorrection.sequence (QubitLayout.canonical _) .empty
        (word capacity .numerator)
        (Word.PhaseCorrection.selected fun index => outcome.val.testBit index.val)).nativeWord ++
        ((compute params within odd bit outside).dagger
          (AlgorithmGate.oracleFreeAdjoints .empty)).nativeWord)) ++
      (inactiveProgram bit separate outcome).nativeWord =
    ((Sparse.compute params within odd bit outside).nativeWord ++
      ((Word.PhaseCorrection.sequence (QubitLayout.canonical _) .empty
        (Sparse.word capacity .numerator)
        (Word.PhaseCorrection.selected fun index => outcome.val.testBit index.val)).nativeWord ++
        ((Sparse.compute params within odd bit outside).dagger
          (AlgorithmGate.oracleFreeAdjoints .empty)).nativeWord)) ++
      (Sparse.inactiveProgram bit separate outcome).nativeWord
  rw [phase_sequence_nativeWord, inactiveProgram_nativeWord]
  rfl

lemma recomputedProgram_applyVec (environment : OracleModel.empty.Interpretation)
    (state : Point.Window.Raw capacity) (outcome : Fin (2 ^ capacity))
    (clean : Frame.numerator state.1 = 0) (flags : Sparse.FlagsClean state.1)
    (admitted : bit.get state.1 = true →
      Arithmetic.Sparse.Canonical params (Sparse.source params state.1)) :
    (recomputedProgram params within odd bit outside outcome).applyVec environment (ket state).vec =
      WalshHadamard.walshSign outcome (Sparse.computedWord params within bit state.1) •
        (ket state).vec := by
  have actual := MeasuredUncompute.Recompute.recompute_phase_ket
    (QubitLayout.canonical _) (compute params within odd bit outside)
    (compute_realizes params within odd bit outside environment) (word capacity .numerator)
    (fun index => outcome.val.testBit index.val) state
  have character := MeasuredUncompute.measuredCorrection_sign_walsh
    (word capacity .numerator) (computeStep params within odd bit outside state)
    (Sparse.computedWord params within bit state.1) outcome (fun index =>
      (word_get capacity .numerator index _).trans
        (congrArg (fun value : Fin (2 ^ capacity) => value.val.testBit index.val)
          (Sparse.compute_numerator params within odd bit outside state.1 clean flags admitted)))
  exact actual.trans (congrArg (fun coefficient : ℂ => coefficient • (ket state).vec) character)

lemma inactiveProgram_applyVec (environment : OracleModel.empty.Interpretation)
    (state : Point.Window.Raw capacity) (outcome : Fin (2 ^ capacity)) :
    (inactiveProgram bit separate outcome).applyVec environment (ket state).vec =
      (if bit.get state.1 = false then
        WalshHadamard.walshSign outcome (Frame.work1 state.1) else 1) • (ket state).vec := by
  have actual := Word.PhaseCorrection.Controlled.controlledPhaseCorrection_sequence_ket
    (environment := environment) (QubitLayout.canonical _) .empty (control bit)
    (word capacity .work1) (control_word_ne bit separate) false
    (Word.PhaseCorrection.selected fun index => outcome.val.testBit index.val) state
  have character := MeasuredUncompute.measuredCorrection_sign_walsh
    (word capacity .work1) state (Frame.work1 state.1) outcome
    (fun index => word_get capacity .work1 index state)
  rw [character] at actual
  exact actual

/-- Every original point, address and deficit coordinate returns with the exact full-mask
character. -/
lemma program_applyVec (environment : OracleModel.empty.Interpretation)
    (state : Point.Window.Raw capacity) (outcome : Fin (2 ^ capacity))
    (clean : Frame.numerator state.1 = 0) (flags : Sparse.FlagsClean state.1)
    (admitted : bit.get state.1 = true →
      Arithmetic.Sparse.Canonical params (Sparse.source params state.1)) :
    (program params within odd bit outside separate outcome).applyVec environment (ket state).vec =
      WalshHadamard.walshSign outcome (Sparse.savedWord params within bit state.1) •
        (ket state).vec := by
  rw [program, UnitaryCircuit.applyVec_seq,
    recomputedProgram_applyVec params within odd bit outside environment state outcome
      clean flags admitted, UnitaryCircuit.applyVec_smul,
    inactiveProgram_applyVec bit separate environment state outcome, smul_smul]
  cases selected : bit.get state.1 <;>
    simp only [Sparse.computedWord, Sparse.savedWord, selected, Bool.false_eq_true,
      Bool.true_eq_false, ite_false, ite_true, WalshHadamard.walshSign_zero_right, one_mul, mul_one]

/-- Arbitrary complete-bank families and external Reference retain their original relative
phases. -/
lemma program_reference (environment : OracleModel.empty.Interpretation)
    (outcome : Fin (2 ^ capacity)) {Reference : Register} {Index : Type} [Fintype Index]
    (states : Index → Point.Window.Raw capacity)
    (clean : ∀ index, Frame.numerator (states index).1 = 0)
    (flags : ∀ index, Sparse.FlagsClean (states index).1)
    (admitted : ∀ index, bit.get (states index).1 = true →
      Arithmetic.Sparse.Canonical params (Sparse.source params (states index).1))
    (reference : Index → Reference.Index) (amplitude : Index → ℂ) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        ((program params within odd bit outside separate outcome).matrix environment)
          (1 : UnitaryOperator Reference))
      (∑ index, amplitude index • (NormalizedVector.ket
        (R := (QubitLayout.canonical (Point.Window.encoding capacity).width).toQuantum.register.prod
          Reference)
        ((QubitLayout.canonical _).basisEquiv.symm ((Point.Window.encoding capacity).encode
          (states index)), reference index)).vec) =
      ∑ index, (amplitude index * WalshHadamard.walshSign outcome
        (Sparse.savedWord params within bit (states index).1)) • (NormalizedVector.ket
          (R :=
              (QubitLayout.canonical (Point.Window.encoding capacity).width).toQuantum.register.prod
            Reference)
          ((QubitLayout.canonical _).basisEquiv.symm ((Point.Window.encoding capacity).encode
            (states index)), reference index)).vec := by
  rw [HilbertOperator.applyVec_sum]
  apply Finset.sum_congr rfl
  intro index _
  rw [HilbertOperator.applyVec_smul]
  have action := Sparse.reference_ket (program params within odd bit outside separate outcome)
    environment _ _ (program_applyVec params within odd bit outside separate environment
      (states index) outcome (clean index) (flags index) (admitted index)) (reference index)
  exact (congrArg (fun vector => amplitude index • vector) action).trans (smul_smul _ _ _)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Phase.Window
