/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Product

/-!
# Actual inactive clean Horner execution on arbitrary source words

Only the target and three real arithmetic flags are initialized. The source,
multiplier and complete retained caller component have arbitrary values.
Every actual selected addition is disabled; actual target doublings retain
zero. No canonical-source promise is needed in this branch.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

variable (params : Parameters) (odd : modulus params % 2 = 1)
  {Saved : Type} (saved : BinaryLabelEncoding Saved)
  (multiplier : QuantumMultiplier params saved) (outer : EncodedBit saved)
  (outerMultiplier : ∀ index,
    (operandSavedBit params saved outer).wire ≠
      (operandMultiplierBit params saved (multiplier.ports index)).wire)

/-- A disabled real latch/add/unlatch stage retains arbitrary original words and work. -/
lemma stage_inactive (port : MultiplierPort params saved)
    (separate : (operandSavedBit params saved outer).wire ≠
      (operandMultiplierBit params saved port).wire)
    (source target : Word params) (reduction work : Bool) (retained : Saved)
    (disabled : outer.get retained = false) :
    stepList (stageGates params saved port outer separate)
        ((((source, target), reduction), (false, work)), retained) =
      ((((source, target), reduction), (false, work)), retained) := by
  have latch := latch_step params saved port outer source target reduction false work retained
  simp only [disabled, Bool.false_and, Bool.xor_false] at latch
  let state : OperandRegisters params Saved :=
    ((((source, target), reduction), (false, work)), retained)
  have body : stepList (operandAdditionGates params saved) state = state :=
    (operandAdditionGates_step params saved state).trans
      (congrArg (fun originalPrefix : Controlled.SelectedRegisters params =>
        (originalPrefix, retained))
        (Controlled.controlledAddition_of_selector_false params state.1 rfl))
  have actual := Selection.gates_step (operandSavedBit params saved outer)
    (operandMultiplierBit params saved port) (operandLatchBit params saved) separate
    (operandSaved_latch_ne params saved outer) (operandMultiplier_latch_ne params saved port)
    (operandAdditionGates params saved) state
  have afterBody := (congrArg (stepList (operandAdditionGates params saved)) latch).trans body
  exact actual.trans ((congrArg
    (toffoliStep (operandSavedBit params saved outer) (operandMultiplierBit params saved port)
      (operandLatchBit params saved)) afterBody).trans latch)

private lemma cleanRound_inactive (source : Word params) (retained : Saved)
    (disabled : outer.get retained = false) (index : Fin (width params)) :
    cleanRoundStep params odd saved multiplier outer outerMultiplier index
        ((((source, zeroWord params), false), (false, false)), retained) =
      ((((source, zeroWord params), false), (false, false)), retained) := by
  have addition := stage_inactive params saved outer (multiplier.ports (highIndex params index))
    (outerMultiplier (highIndex params index)) source (zeroWord params)
    false false retained disabled
  by_cases first : index.val = 0
  · exact (ite_eq_left first).trans addition
  · have doubled := operandDoubling_clean_canonical params odd saved source (zeroWord params)
      (zeroWord_canonical params) false false retained
    rw [doubledWord_zero params] at doubled
    exact (ite_eq_right first).trans ((congrArg
      (stepList (stageGates params saved (multiplier.ports (highIndex params index)) outer
        (outerMultiplier (highIndex params index)))) doubled).trans addition)

private lemma stepList_fixed {Data : Type} (steps : List (Data → Data)) (state : Data)
    (fixed : ∀ step ∈ steps, step state = state) :
    UnitaryCircuit.Realizes.stepList steps state = state := by
  induction steps with
  | nil => rfl
  | cons first rest ih =>
      change UnitaryCircuit.Realizes.stepList rest (first state) = state
      rw [fixed first (List.mem_cons_self)]
      exact ih (fun step present => fixed step (List.mem_cons_of_mem first present))

/-- The complete actual raw schedule is identity on every inactive clean-target label. -/
lemma clean_inactive (source : Word params) (retained : Saved)
    (disabled : outer.get retained = false) :
    cleanStep params odd saved multiplier outer outerMultiplier
        ((((source, zeroWord params), false), (false, false)), retained) =
      ((((source, zeroWord params), false), (false, false)), retained) := by
  apply stepList_fixed
  intro step present
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp present
  exact cleanRound_inactive params odd saved multiplier outer outerMultiplier
    source retained disabled index

/-- Full native ket equality retains arbitrary source and multiplier values with exact phase. -/
lemma cleanProgram_inactive (environment : OracleModel.empty.Interpretation)
    (source : Word params) (retained : Saved) (disabled : outer.get retained = false) :
    (cleanProgram params odd saved multiplier outer outerMultiplier).applyNormalized environment
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
          ((operandEncoding params saved).encode
            ((((source, zeroWord params), false), (false, false)), retained)))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((operandEncoding params saved).encode
          ((((source, zeroWord params), false), (false, false)), retained))) :=
  ((clean_realizes params odd saved multiplier outer outerMultiplier environment).apply_encoded_ket
    _).trans
    (congrArg (fun state => NormalizedVector.ket
      ((QubitLayout.canonical _).basisEquiv.symm ((operandEncoding params saved).encode state)))
        (clean_inactive params odd saved multiplier outer outerMultiplier source retained disabled))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner
