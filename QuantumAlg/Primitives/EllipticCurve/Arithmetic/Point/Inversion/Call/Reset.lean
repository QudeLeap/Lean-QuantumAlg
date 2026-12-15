/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Reuse
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Reuse.Forward
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame
import all QuantumAlg.Components.Encoded.BitGates.Word.ConstantXor
import all QuantumAlg.Components.Encoded.BitGates.GateSpec
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Reset
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Ports
import all QuantumAlg.Util.NumberTheory.SharedEEA.InverseOutput.Canonical

/-!
# Actual full-Y reset discharges the original reused EEA boundary

The original full-capacity physical numerator is measured and reset by the
existing Word circuit. Complete selected source, saved physical A, pool and
controls are transported through that actual label update. Forward remains
the original reused forward; backward remains its original reused backward.
The actual post-reset complement is retained even when it differs from the
pre-reset complement. No high-bit premise is imposed on arbitrary saved Y.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call

noncomputable section

open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement
open QuantumAlg.EncodedBit
open QuantumAlg.EncodedBit.WindowLookup

/-- All actual original numerical Y positions, including every capacity high bit. -/
def numeratorWord (capacity : Nat) : EncodedBit.Word (Frame.encoding capacity) capacity :=
  ⟨Frame.numeratorBit capacity⟩

lemma numeratorWord_distinct (capacity : Nat) :
    Function.Injective fun index => ((numeratorWord capacity).bit index).wire :=
  WordPort.bit_index_injective capacity .numerator

variable {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (sameWires : (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (output : Fin capacity → CWriteRef ctx (.finite 2))
    (outputDistinct : Function.Injective fun index => (output index).key)
    (mask : CWriteRef ctx (.bits capacity))

/-- The existing actual Word reset's label action on precisely the original full Y word. -/
abbrev resetState (store : Execution.Store ctx) (state : Frame.Raw capacity) : Frame.Raw capacity :=
  Reset.Word.resetState (services := services) (QubitLayout.canonical _) sameWires
    (numeratorWord capacity) output mask store state

/-- All scanned register, metadata and pool fields and all C/N/W survive the actual reset. -/
lemma resetState_retained (store : Execution.Store ctx) (state : Frame.Raw capacity) :
    ((resetState (services := services) sameWires output mask store state).1.1,
      (resetState
          (services := services) sameWires output mask store state).2) = (state.1.1, state.2) := by
  unfold resetState Reset.Word.resetState measuredWordResetStep
  exact xorNumerator_retained _ state

/-- The actual reset changes no other field, independently of its stored outcome values. -/
lemma resetState_shape (store : Execution.Store ctx) (state : Frame.Raw capacity) :
    resetState (services := services) sameWires output mask store state =
      withNumerator state (Frame.numerator (resetState
          (services := services) sameWires output mask store state)) := by
  have retained := resetState_retained (services := services) sameWires output mask store state
  apply Prod.ext
  · apply Prod.ext
    · exact congrArg
        (fun value : Scanned.Data capacity × ControlledResidentFrame.Flags => value.1) retained
    · rfl
  · exact congrArg
      (fun value : Scanned.Data capacity × ControlledResidentFrame.Flags => value.2) retained

include outputDistinct in
/-- Every original Y bit is zero, so the complete capacity word is zero. -/
lemma resetState_numerator (store : Execution.Store ctx) (state : Frame.Raw capacity) :
    Frame.numerator (resetState (services := services) sameWires output mask store state) = 0 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have actual := Reset.Word.resetState_bit_zero (services := services)
    (QubitLayout.canonical _) sameWires (numeratorWord capacity) (numeratorWord_distinct capacity)
    output outputDistinct mask store state index
  exact ((Frame.numeratorBit_get capacity index _).symm.trans actual).trans
    (Nat.zero_testBit index.val).symm

include outputDistinct in
/-- This whole-label equation is derived from the actual reset, not granted as an overwrite. -/
lemma resetState_eq (store : Execution.Store ctx) (state : Frame.Raw capacity) :
    resetState
        (services := services) sameWires output mask store state = withNumerator state 0 := by
  rw [resetState_shape (services := services) sameWires output mask store state,
    resetState_numerator (services := services) sameWires output outputDistinct mask store state]

include outputDistinct in
lemma resetState_source {small : Nat} (within : small ≤ capacity)
    (store : Execution.Store ctx) (state : Frame.Raw capacity) :
    Readout.source within (resetState (services := services) sameWires output mask store state) =
      (((Readout.source within state).1.1, 0), (Readout.source within state).2) := by
  rw [resetState_eq
      (services := services) sameWires output outputDistinct, source_withNumerator_zero]

/-- This is equality of the original full saved physical word, with the necessary reversal. -/
lemma resetState_savedA {small : Nat} (within : small ≤ capacity)
    (store : Execution.Store ctx) (state : Frame.Raw capacity) :
    Readout.savedA within (resetState (services := services) sameWires output mask store state) =
      Readout.savedA within state := by
  rw [resetState_shape
      (services := services) sameWires output mask store state, savedA_withNumerator]

lemma resetState_pool {small : Nat} (within : small ≤ capacity)
    (store : Execution.Store ctx) (state : Frame.Raw capacity)
    (clean : SelectedCleanPool within state) :
    SelectedCleanPool within (resetState
        (services := services) sameWires output mask store state) := by
  rw [resetState_shape (services := services) sameWires output mask store state]
  exact selectedCleanPool_withNumerator within state _ clean

lemma resetState_register {small : Nat} (within : small ≤ capacity)
    (store : Execution.Store ctx) (state : Frame.Raw capacity)
    (bit : EncodedBit (SharedEEA.encoding small)) :
    (carrierBit within (ControlledResidentReuse.WidthPlacement.registerBit small bit)).get
        (resetState (services := services) sameWires output mask store state) =
      (carrierBit within
        (ControlledResidentReuse.WidthPlacement.registerBit small bit)).get state := by
  rw [resetState_shape (services := services) sameWires output mask store state]
  exact register_withNumerator within state _ bit

/-- The real selected C/N/W values are retained even without any source initialization promise. -/
lemma resetState_flags (store : Execution.Store ctx) (state : Frame.Raw capacity) :
    (resetState (services := services) sameWires output mask store state).2 = state.2 :=
  congrArg (fun value : Scanned.Data capacity × ControlledResidentFrame.Flags => value.2)
    (resetState_retained (services := services) sameWires output mask store state)

/-- The actual normal output's complete selected Work2 is the source's canonical inverse. -/
lemma normal_result_selected_canonical (modulus : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) (input : Fin (2 ^ modulus.size))
    (coprime : Nat.Coprime input.val modulus) (positive : 0 < input.val)
    (bounded : input.val < modulus) (numerator : Fin (2 ^ modulus.size))
    (flags : ControlledResidentFrame.Flags) (saved : Complement within) :
    (ControlledResidentFrame.value (Readout.source within (assemble within
      (ControlledResident.result modulus input positive bounded numerator
        (0, (0, false)) flags) saved))).val < modulus := by
  rw [source_assemble, ControlledResident.result_value]
  exact NumberTheory.SharedEEA.InverseOutput.word_lt_modulus modulus input.val nontrivial
    coprime positive bounded

/-- Field Fits follows from the real selected inverse and the actual modulus bound. -/
lemma normal_result_selected_fits (modulus : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) (input : Fin (2 ^ modulus.size))
    (coprime : Nat.Coprime input.val modulus) (positive : 0 < input.val)
    (bounded : input.val < modulus) (numerator : Fin (2 ^ modulus.size))
    (flags : ControlledResidentFrame.Flags) (saved : Complement within)
    (fieldWidth : Nat) (modulusBound : modulus ≤ 2 ^ fieldWidth) :
    (ControlledResidentFrame.value (Readout.source within (assemble within
      (ControlledResident.result modulus input positive bounded numerator
        (0, (0, false)) flags) saved))).val < 2 ^ fieldWidth :=
  (normal_result_selected_canonical modulus within nontrivial input coprime positive bounded
    numerator flags saved).trans_le modulusBound

include outputDistinct in
/-- Every actual full-C measurement branch has its full-C character, including dirty high Y. -/
lemma resetBranch_ket (store : Execution.Store ctx) (state : Frame.Raw capacity)
    (outcome : Fin (2 ^ capacity)) (environment : OracleModel.empty.Interpretation)
    {Reference : Register} (reference : Reference.Index) :
    (Reset.Word.branchOperator (services := services) (QubitLayout.canonical _)
      sameWires (numeratorWord capacity) (numeratorWord_distinct capacity) output mask store
      outcome state environment Reference).applyVec
      (NormalizedVector.ket (R := Register.prod ctx.register Reference)
        (measuredEncodedBasis (QubitLayout.canonical _) sameWires state, reference)).vec =
      (NormalizedVector.invSqrt2 ^ capacity *
        WalshHadamard.walshSign outcome (Frame.numerator state)) •
        (NormalizedVector.ket (R := Register.prod ctx.register Reference)
          (measuredEncodedBasis (QubitLayout.canonical _) sameWires
            (resetState
                (services := services) sameWires output mask store state), reference)).vec := by
  have actual := Reset.Word.branchOperator_ket_low (services := services)
    (QubitLayout.canonical _) sameWires (numeratorWord capacity) (numeratorWord_distinct capacity)
    output (Nat.le_refl capacity) outputDistinct mask store (Frame.numerator state) outcome state
    (Frame.numeratorBit_get capacity · state)
    (by intro index outside; have bound := index.isLt; omega) environment reference
  rw [Frame.Field.lowWord_self, Frame.Field.lowWord_self] at actual
  simp only [Reset.Word.namedOutcome, numeratorWord, numeratorOutcome_eq] at actual
  rw [resetState_eq (services := services) sameWires output outputDistinct]
  exact actual

include outputDistinct in
/-- The original forward consumes actual full-Y reset and the prior complete initial history. -/
lemma reusedForward_after_reset (modulus : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation)
    (input : Fin (2 ^ modulus.size)) (coprime : Nat.Coprime input.val modulus)
    (positive : 0 < input.val) (bounded : input.val < modulus)
    (store : Execution.Store ctx) (state : Frame.Raw capacity)
    (clean : SelectedCleanPool within state)
    (selected : (Frame.normalBit capacity).get state = true)
    (retained : ∀ bit : EncodedBit (SharedEEA.encoding modulus.size),
      modulus.size ≤ bit.wire.val →
        (carrierBit within (ControlledResidentReuse.WidthPlacement.registerBit
          modulus.size bit)).get state =
            bit.get (ControlledResident.initial modulus input 0 (0, (0, false)) state.2).1.1.1) :
    (Reuse.forward modulus capacity within nontrivial).applyNormalized environment
      (ket capacity (resetState (services := services) sameWires output mask store state)) =
      ket capacity (assemble within
        (ControlledResidentReuse.result modulus input positive bounded (Readout.savedA within state)
          (0, (0, false)) state.2)
        (complement within (resetState
            (services := services) sameWires output mask store state))) := by
  have actual := Reuse.forward_saved_reset modulus capacity within nontrivial environment
    input coprime positive bounded (resetState
        (services := services) sameWires output mask store state)
    (resetState_pool (services := services) sameWires output mask within store state clean)
    (by rw [resetState_eq (services := services) sameWires output outputDistinct]; exact selected)
    (by
      intro bit outside
      rw [resetState_register (services := services) sameWires output,
        resetState_flags (services := services) sameWires output]
      exact retained bit outside)
    (by
      intro index
      exact Reset.Word.resetState_bit_zero (services := services) (QubitLayout.canonical _)
        sameWires (numeratorWord capacity) (numeratorWord_distinct capacity)
        output outputDistinct mask store state ⟨index.val, by have bound := index.isLt; omega⟩)
  rw [resetState_savedA (services := services) sameWires output,
    resetState_flags (services := services) sameWires output] at actual
  exact actual

include outputDistinct in
/-- The original backward consumes actual full-Y reset and the prior complete final history. -/
lemma reusedBackward_after_reset (modulus : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation)
    (input : Fin (2 ^ modulus.size)) (coprime : Nat.Coprime input.val modulus)
    (positive : 0 < input.val) (bounded : input.val < modulus)
    (store : Execution.Store ctx) (state : Frame.Raw capacity)
    (clean : SelectedCleanPool within state)
    (selected : (Frame.normalBit capacity).get state = true)
    (retained : ∀ bit : EncodedBit (SharedEEA.encoding modulus.size),
      modulus.size ≤ bit.wire.val →
        (carrierBit within (ControlledResidentReuse.WidthPlacement.registerBit
          modulus.size bit)).get state =
            bit.get (ControlledResident.result modulus input positive bounded
              0 (0, (0, false)) state.2).1.1.1) :
    (Reuse.backward modulus capacity within nontrivial).applyNormalized environment
      (ket capacity (resetState (services := services) sameWires output mask store state)) =
      ket capacity (assemble within
        (ControlledResidentReuse.initial modulus input (Readout.savedA within state)
          (0, (0, false)) state.2)
        (complement within (resetState
            (services := services) sameWires output mask store state))) := by
  have actual := Reuse.backward_saved_reset modulus capacity within nontrivial environment
    input coprime positive bounded (resetState
        (services := services) sameWires output mask store state)
    (resetState_pool (services := services) sameWires output mask within store state clean)
    (by rw [resetState_eq (services := services) sameWires output outputDistinct]; exact selected)
    (by
      intro bit outside
      rw [resetState_register (services := services) sameWires output,
        resetState_flags (services := services) sameWires output]
      exact retained bit outside)
    (by
      intro index
      exact Reset.Word.resetState_bit_zero (services := services) (QubitLayout.canonical _)
        sameWires (numeratorWord capacity) (numeratorWord_distinct capacity)
        output outputDistinct mask store state ⟨index.val, by have bound := index.isLt; omega⟩)
  rw [resetState_savedA (services := services) sameWires output,
    resetState_flags (services := services) sameWires output] at actual
  exact actual

/-- Disabled original EEA forwards retain their full original source and dirty complement domain. -/
lemma reusedForward_after_reset_disabled (modulus : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation)
    (store : Execution.Store ctx) (state : Frame.Raw capacity)
    (clean : SelectedCleanPool within state) (control : state.1.1.1.control = false)
    (disabled : (Frame.normalBit capacity).get state = false) :
    (Reuse.forward modulus capacity within nontrivial).applyNormalized environment
      (ket capacity (resetState (services := services) sameWires output mask store state)) =
      ket capacity (resetState (services := services) sameWires output mask store state) := by
  apply Reuse.forward_apply_disabled modulus capacity within nontrivial environment
    (resetState (services := services) sameWires output mask store state)
  · exact resetState_pool (services := services) sameWires output mask within store state clean
  · exact (congrArg (fun pair => pair.1.1.control)
      (resetState_retained (services := services) sameWires output mask store state)).trans control
  · exact (congrArg (fun flags => flags.2.1)
      (resetState_flags (services := services) sameWires output mask store state)).trans disabled

/-- The inactive original backward adds no arithmetic or high-zero premise. -/
lemma reusedBackward_after_reset_disabled (modulus : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation)
    (store : Execution.Store ctx) (state : Frame.Raw capacity)
    (clean : SelectedCleanPool within state) (control : state.1.1.1.control = false)
    (disabled : (Frame.normalBit capacity).get state = false) :
    (Reuse.backward modulus capacity within nontrivial).applyNormalized environment
      (ket capacity (resetState (services := services) sameWires output mask store state)) =
      ket capacity (resetState (services := services) sameWires output mask store state) := by
  apply Reuse.backward_apply_disabled modulus capacity within nontrivial environment
    (resetState (services := services) sameWires output mask store state)
  · exact resetState_pool (services := services) sameWires output mask within store state clean
  · exact (congrArg (fun pair => pair.1.1.control)
      (resetState_retained (services := services) sameWires output mask store state)).trans control
  · exact (congrArg (fun flags => flags.2.1)
      (resetState_flags (services := services) sameWires output mask store state)).trans disabled

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call
