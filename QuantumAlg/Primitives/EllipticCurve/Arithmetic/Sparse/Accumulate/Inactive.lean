/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Square.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Inactive

/-!
# Exact inactive cancellation of actual MAC source traversals

Every multiplier-bit selected addition is identity. The actual unconditional
source doublings are retained and canceled by their same literal complete
inverse. The original source, accumulator and multiplier need no canonical
premise. The square still performs its actual original-word copy and uncopy.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate

noncomputable section

open QuantumAlg.EncodedBit GateSpec Horner ModularAddition

variable (params : Parameters) (odd : modulus params % 2 = 1)
  {Saved : Type} (saved : BinaryLabelEncoding Saved)
  (multiplier : (RetainedMultiplier params) saved) (outer : EncodedBit saved)
  (outerMultiplier : ∀ index,
    ((operandSavedBit params) saved outer).wire ≠
      ((operandMultiplierBit params) saved (.retained (multiplier.bits index))).wire)

-- Keep the native raw maps opaque except at the explicit projection/inverse bridges.
attribute [local irreducible] sourceDoublingStep inverseSourceDoublingStep
  Doubling.doublingStep

private def flagsAndSaved (state : (OperandRegisters params) Saved) : (Bool × Bool) × Saved :=
  (state.1.2, state.2)

private lemma saved_of_retained {initial final : (OperandRegisters params) Saved}
    (retained : (flagsAndSaved params) final = (flagsAndSaved params) initial) : final.2 =
        initial.2 :=
  congrArg (fun value : (Bool × Bool) × Saved => value.2) retained

private lemma latch_of_retained {initial final : (OperandRegisters params) Saved}
    (retained : (flagsAndSaved params) final = (flagsAndSaved params) initial) : final.1.2.1 =
        initial.1.2.1 :=
  congrArg (fun value : (Bool × Bool) × Saved => value.1.1) retained

private lemma swapped_action_retained (action : (Registers params) → (Registers params))
    (state : (OperandRegisters params) Saved) :
    (flagsAndSaved params)
        ((swapOperands params) ((action ((swapOperands params) state).1.1, ((swapOperands params)
            state).1.2),
          ((swapOperands params) state).2)) = (flagsAndSaved params) state := rfl

private lemma doubling_retained (state : (OperandRegisters params) Saved) :
    (flagsAndSaved params) ((sourceDoublingStep params odd) saved state) = (flagsAndSaved params)
        state := by
  unfold sourceDoublingStep
  exact (congrArg (fun current : (OperandRegisters params) Saved => (flagsAndSaved params)
      ((swapOperands params) current))
    ((operandDoublingGates_step params odd) saved ((swapOperands params) state))).trans
      ((swapped_action_retained params) (Doubling.doublingStep params odd) state)

private lemma iterated_retained (count : Nat) (state : (OperandRegisters params) Saved) :
    (flagsAndSaved params) (((sourceDoublingStep params odd) saved)^[count] state) =
        (flagsAndSaved params) state := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [Function.iterate_succ_apply']
      exact ((doubling_retained params odd) saved (((sourceDoublingStep params odd)
          saved)^[count] state)).trans ih

private lemma doubling_inverse :
    Function.LeftInverse ((inverseSourceDoublingStep params odd) saved) ((sourceDoublingStep
        params odd) saved) := by
  intro state
  have twice (original : (OperandRegisters params) Saved) : (swapOperands params) ((swapOperands
      params) original) =
      original := rfl
  have inverse (original : (OperandRegisters params) Saved) :
      stepList ((operandInverseDoublingGates params odd) saved)
          (stepList ((operandDoublingGates params odd) saved) original) = original := by
    simp only [operandInverseDoublingGates,Doubling.inverseDoublingGates, List.map_reverse]
    exact stepList_reverse_stepList ((operandDoublingGates params odd) saved) original
  rw [inverseSourceDoublingStep,sourceDoublingStep, twice, inverse, twice]

private lemma stage_inactive_state (port : (MultiplierPort params) saved)
    (separate : ((operandSavedBit params) saved outer).wire ≠ ((operandMultiplierBit params)
        saved port).wire)
    (state : (OperandRegisters params) Saved) (disabled : outer.get state.2 = false)
    (latchZero : state.1.2.1 = false) :
    stepList ((stageGates params) saved port outer separate) state = state := by
  obtain ⟨⟨⟨⟨source, target⟩, reduction⟩, ⟨latch, work⟩⟩, retained⟩ := state
  change latch = false at latchZero
  subst latch
  exact (Horner.stage_inactive params) saved outer port separate source target reduction work
      retained
    disabled

private lemma forwardRound_inactive (state : (OperandRegisters params) Saved)
    (disabled : outer.get state.2 = false) (latchZero : state.1.2.1 = false)
    (index : Fin (width params)) :
    (forwardRoundStep params odd) saved multiplier outer outerMultiplier index state =
      if index.val = 0 then state else (sourceDoublingStep params odd) saved state := by
  have first := (stage_inactive_state params) saved outer (.retained (multiplier.bits index))
    (outerMultiplier index) state disabled latchZero
  have retained := (doubling_retained params odd) saved state
  have savedEqual := (saved_of_retained params) retained
  have latchEqual := (latch_of_retained params) retained
  have next := (stage_inactive_state params) saved outer (.retained (multiplier.bits index))
    (outerMultiplier index) ((sourceDoublingStep params odd) saved state)
    ((congrArg outer.get savedEqual).trans disabled) (latchEqual.trans latchZero)
  by_cases initial : index.val = 0
  · exact (ite_eq_left initial).trans (first.trans (ite_eq_left initial).symm)
  · exact (ite_eq_right initial).trans (next.trans (ite_eq_right initial).symm)

private lemma forwardPrefix_inactive (state : (OperandRegisters params) Saved)
    (disabled : outer.get state.2 = false) (latchZero : state.1.2.1 = false)
    (count : Nat) (within : count ≤ (width params)) :
    UnitaryCircuit.Realizes.stepList
        ((List.ofFn ((forwardRoundStep params odd) saved multiplier outer outerMultiplier)).take
            count) state =
      ((sourceDoublingStep params odd) saved)^[count - 1] state := by
  induction count with
  | zero => rfl
  | succ count ih =>
      let steps := List.ofFn ((forwardRoundStep params odd) saved multiplier outer outerMultiplier)
      have bounded : count < (width params) := by omega
      have listBound : count < steps.length := by
        simpa only [steps, List.length_ofFn] using bounded
      have previous := ih (by omega)
      have selected : steps.get ⟨count, listBound⟩ =
          (forwardRoundStep params odd) saved multiplier outer outerMultiplier ⟨count, bounded⟩
              := by
        simp only [steps, List.get_ofFn, Fin.cast_mk]
      let current := ((sourceDoublingStep params odd) saved)^[count - 1] state
      have preserved := (iterated_retained params odd) saved (count - 1) state
      have off : outer.get current.2 = false :=
        (congrArg outer.get ((saved_of_retained params) preserved)).trans disabled
      have clean : current.1.2.1 = false :=
        ((latch_of_retained params) preserved).trans latchZero
      have round := (forwardRound_inactive params odd) saved multiplier outer outerMultiplier
          current off clean
        ⟨count, bounded⟩
      have last : (if count = 0 then current else (sourceDoublingStep params odd) saved current) =
          ((sourceDoublingStep params odd) saved)^[count + 1 - 1] state := by
        by_cases initial : count = 0
        · subst count
          rfl
        · rw [ite_eq_right initial]
          have next : count - 1 + 1 = count + 1 - 1 := by omega
          exact (Function.iterate_succ_apply' ((sourceDoublingStep params odd) saved) (count - 1)
            state).symm.trans
            (congrArg (fun index => ((sourceDoublingStep params odd) saved)^[index] state) next)
      have actual := UnitaryCircuit.Realizes.stepList_take_succ steps count listBound state
      exact actual.trans ((congrArg (steps.get ⟨count, listBound⟩) previous).trans
        ((congrFun selected _).trans (round.trans last)))

/-- Disabled MAC retains arbitrary words and work using the real complete inverse traversal. -/
lemma fullStep_inactive (state : (OperandRegisters params) Saved) (disabled : outer.get state.2 =
    false)
    (latchZero : state.1.2.1 = false) :
    (fullStep params odd) saved multiplier outer outerMultiplier state = state := by
  have prefixActual := (forwardPrefix_inactive params odd) saved multiplier outer outerMultiplier
      state disabled
    latchZero (width params) le_rfl
  have complete : (List.ofFn ((forwardRoundStep params odd) saved multiplier outer
      outerMultiplier)).take (width params) =
      List.ofFn ((forwardRoundStep params odd) saved multiplier outer outerMultiplier) :=
    List.take_of_length_le (by simp only [List.length_ofFn, le_refl])
  have forward : (forwardStep params odd) saved multiplier outer outerMultiplier state =
      ((sourceDoublingStep params odd) saved)^[(width params) - 1] state :=
    (congrArg (fun steps => UnitaryCircuit.Realizes.stepList steps state) complete).symm.trans
      prefixActual
  exact (congrArg (((inverseSourceDoublingStep params odd) saved)^[(width params) - 1])
      forward).trans
    (((doubling_inverse params odd) saved).iterate ((width params) - 1) state)

lemma program_inactive (environment : OracleModel.empty.Interpretation)
    (state : (OperandRegisters params) Saved) (disabled : outer.get state.2 = false)
    (latchZero : state.1.2.1 = false) :
    ((program params odd) saved multiplier outer outerMultiplier).applyNormalized environment
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
          (((operandEncoding params) saved).encode state))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        (((operandEncoding params) saved).encode state)) :=
  (((realizes params odd) saved multiplier outer outerMultiplier environment).apply_encoded_ket
      state).trans
    (congrArg (fun label => NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
      (((operandEncoding params) saved).encode label)))
        ((fullStep_inactive params odd) saved multiplier outer outerMultiplier state disabled
            latchZero))

namespace Inverse

lemma program_inactive (environment : OracleModel.empty.Interpretation)
    (state : (OperandRegisters params) Saved) (disabled : outer.get state.2 = false)
    (latchZero : state.1.2.1 = false) :
    ((program params odd) saved multiplier outer outerMultiplier).applyNormalized environment
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
          (((operandEncoding params) saved).encode state))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        (((operandEncoding params) saved).encode state)) := by
  let initial := NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
    (((operandEncoding params) saved).encode state))
  have forward := (Accumulate.program_inactive params odd) saved multiplier outer outerMultiplier
      environment
    state disabled latchZero
  have canceled := UnitaryCircuit.Realizes.dagger_applyNormalized_applyNormalized
    ((Accumulate.program params odd) saved multiplier outer outerMultiplier)
    ((program params odd) saved multiplier outer outerMultiplier)
    ((matrix_inverse params odd) saved multiplier outer outerMultiplier environment) initial
  exact (congrArg (((program params odd) saved multiplier outer outerMultiplier).applyNormalized
      environment)
    forward).symm.trans canceled

end Inverse

namespace Square

variable {Rest : Type} (rest : BinaryLabelEncoding Rest) (selector : EncodedBit rest)

/-- Both actual copies execute and cancel around a disabled MAC on arbitrary original words. -/
lemma program_inactive (environment : OracleModel.empty.Interpretation) (source target : (Word
    params))
    (retained : Rest) (disabled : selector.get retained = false) :
    ((program params odd) rest selector).applyNormalized environment
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
          (((operandEncoding params) ((savedEncoding params) rest)).encode
            ((((source, target), false), (false, false)), ((zeroWord params), retained))))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        (((operandEncoding params) ((savedEncoding params) rest)).encode
          ((((source, target), false), (false, false)), ((zeroWord params), retained)))) := by
  let ket := fun state => NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
    (((operandEncoding params) ((savedEncoding params) rest)).encode state))
  have copied : ((copyProgram params) rest).applyNormalized environment
      (ket ((((source, target), false), (false, false)), ((zeroWord params), retained))) =
        ket ((((source, target), false), (false, false)), (source, retained)) :=
    (((copy_realizes params) rest environment).apply_encoded_ket _).trans
      (congrArg ket ((copy_clean params) rest _ retained))
  have inactive := (Inverse.program_inactive params odd) ((savedEncoding params) rest)
      ((Square.multiplier params) rest)
    ((outerBit params) rest selector) ((outer_multiplier_ne params) rest selector) environment
    ((((source, target), false), (false, false)), (source, retained)) disabled rfl
  have cleared : ((uncopyProgram params) rest).applyNormalized environment
      (ket ((((source, target), false), (false, false)), (source, retained))) =
        ket ((((source, target), false), (false, false)), ((zeroWord params), retained)) :=
    (((uncopy_realizes params) rest environment).apply_encoded_ket _).trans
      (congrArg ket ((uncopy_clean params) rest _ retained))
  exact UnitaryCircuit.applyNormalized_seq_of_eq copied
    (UnitaryCircuit.applyNormalized_seq_of_eq inactive cleared)

end Square

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate
