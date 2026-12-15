/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Columns
import all QuantumAlg.Core.Base.State.Density.BasisSupport

/-! # Independent numerical target preserving cross-sector and Reference coherences. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Division

noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup Call Call.Sparse

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx)

private def numericalLabel (state : Window.Raw capacity) : Window.Raw capacity :=
  let prepared := Window.Control.prepareStep capacity physical.stream physical.width
    physical.widthBound state
  let value := if Window.Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound prepared then
    Division.quotient params physical.within (Frame.work2 prepared.1) (Frame.numerator prepared.1)
    else Frame.numerator prepared.1
  Swap.windowStep capacity
    (Window.Control.restoreStep capacity physical.stream physical.width physical.widthBound
      (Inversion.Call.withNumerator (Inversion.Call.withSavedWord value prepared.1) 0, prepared.2))

private lemma numericalLabel_ordinary (data : Division.OrdinaryInput params capacity)
    (tail : Window.Address × Window.Extra capacity)
    (selected : Window.Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound (data.seed, tail) = true) :
    numericalLabel physical (Window.Control.restoreStep capacity physical.stream physical.width
      physical.widthBound (data.seed, tail)) =
      Swap.windowStep capacity
        (data.phaseInput physical.stream physical.width physical.widthBound tail) := by
  rw [Division.OrdinaryInput.phaseInput_actual]
  simp only [numericalLabel, Window.Control.prepare_restore, selected, ite_true]
  rw [show Frame.work2 data.seed = data.input from
    Inversion.Normal.Readout.seeded_work2 (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags]
  rw [show Frame.numerator data.seed = data.numerator from
    Inversion.Normal.Readout.seeded_numerator (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags]

private lemma numericalLabel_inactive (state : Window.Raw capacity)
    (enable : (Window.Enable.outputBit capacity).get state = false)
    (digit : Window.Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound state = false) :
    numericalLabel physical state = Swap.windowStep capacity
      (Division.Inactive.phaseInput physical.stream physical.width physical.widthBound state) := by
  simp only [numericalLabel,
    (Division.Inactive.control_steps physical.stream physical.width physical.widthBound state
      enable digit).1, digit, Bool.false_eq_true, ite_false, Division.Inactive.phaseInput]

private def numericalDomain (state : Window.Raw capacity) : Prop :=
  (∃ (data : Division.OrdinaryInput params capacity) (tail : Window.Address × Window.Extra
    capacity),
    data.flags.2.1 = true ∧
    Window.Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound (data.seed, tail) = true ∧
    state = Window.Control.restoreStep capacity physical.stream physical.width
      physical.widthBound (data.seed, tail)) ∨
  (Frame.work1 state.1 = 0 ∧ Save.Sparse.Selected.FlagsClean state.1 ∧
    (Window.Enable.outputBit capacity).get state = false ∧
    Window.Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound state = false ∧
    Inversion.SelectedCleanPool physical.inversionWithin state.1 ∧
    state.1.1.1.1.control = false ∧ (Frame.normalBit capacity).get state.1 = false)

private def admissible (basis : ctx.register.Index) : Prop :=
  ∃ state : Window.Raw capacity,
    measuredEncodedBasis (QubitLayout.canonical _) physical.sameWires state = basis ∧
      numericalDomain physical state

private lemma jointBasis_injective (Reference : Register) :
    Function.Injective (fun input : Window.Raw capacity × Reference.Index =>
      (measuredEncodedBasis (QubitLayout.canonical _) physical.sameWires input.1, input.2)) := by
  intro first second same
  apply Prod.ext
  · apply (Window.encoding capacity).encode_injective
    apply (QubitLayout.canonical _).basisEquiv.symm.injective
    apply (basisOfEqualWires (QubitLayout.canonical _).toQuantum
      ctx.quantumLayout physical.sameWires).injective
    exact congrArg (fun value : ctx.register.Index × Reference.Index => value.1) same
  · exact congrArg (fun value : ctx.register.Index × Reference.Index => value.2) same

private def numericalTarget (Reference : Register) : HilbertOperator (ctx.register.prod
  Reference) :=
  fun row => Function.extend
    (fun input : Window.Raw capacity × Reference.Index =>
      (measuredEncodedBasis (QubitLayout.canonical _) physical.sameWires input.1, input.2))
    (fun input => (vector physical (numericalLabel physical input.1) input.2) row)
    (fun _ => 0)

private lemma target_column (Reference : Register) (state : Window.Raw capacity)
    (reference : Reference.Index) (row : (ctx.register.prod Reference).Index) :
    numericalTarget physical Reference row
        (measuredEncodedBasis (QubitLayout.canonical _) physical.sameWires state, reference) =
      (vector physical (numericalLabel physical state) reference) row :=
  (jointBasis_injective physical Reference).extend_apply _ _ (state, reference)

private lemma supported_column {services : ClassicalOracleModel} {History : Type}
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (seed : Window.Raw capacity) (outcome : Fin (2 ^ capacity))
    {Reference : Register} (basis : (ctx.register.prod Reference).Index)
    (allowed : admissible physical basis.1) (row : (ctx.register.prod Reference).Index) :
    branch physical environment Reference original
      (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
        physical.sameWires (Window.resultWord (Nat.le_refl capacity) .numerator) outcome seed)
      row basis =
      NormalizedVector.invSqrt2 ^ capacity * numericalTarget physical Reference row basis := by
  rcases basis with ⟨basis, reference⟩
  obtain ⟨state, rfl, domain⟩ := allowed
  rw [target_column]
  have action : HilbertOperator.applyVec
      (branch physical environment Reference original
        (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
          physical.sameWires (Window.resultWord (Nat.le_refl capacity) .numerator) outcome seed))
      (vector physical state reference) =
      NormalizedVector.invSqrt2 ^ capacity •
        vector physical (numericalLabel physical state) reference := by
    rcases domain with ordinary | inactive
    · obtain ⟨data, tail, normal, selected, rfl⟩ := ordinary
      rw [numericalLabel_ordinary physical data tail selected]
      exact ordinary_branch physical data normal tail selected separate environment original
        seed outcome reference
    · rcases inactive with ⟨cleanA, flags, enable, digit, pool, control, normal⟩
      rw [numericalLabel_inactive physical state enable digit]
      exact inactive_branch physical state cleanA flags enable digit pool control normal separate
        environment original seed outcome reference
  have column := congrArg (fun value : HilbertVector (ctx.register.prod Reference) => value row)
    action
  simpa only [vector, HilbertOperator.applyVec_ket, PiLp.smul_apply, smul_eq_mul] using column

lemma branch_density {services : ClassicalOracleModel} {History : Type}
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (seed : Window.Raw capacity) (outcome : Fin (2 ^ capacity))
    {Reference : Register} (density : DensityOperator (ctx.register.prod Reference))
    (support : ∀ basis, ¬admissible physical basis.1 → density.matrix basis basis = 0) :
    let actual := branch physical environment Reference original
      (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
        physical.sameWires (Window.resultWord (Nat.le_refl capacity) .numerator) outcome seed)
    let target := numericalTarget physical Reference
    actual * density.matrix * actual.conjTranspose =
      (NormalizedVector.invSqrt2 ^ capacity * star (NormalizedVector.invSqrt2 ^ capacity)) •
        (target * density.matrix * target.conjTranspose) := by
  dsimp only
  have agrees := DensityOperator.conjugation_eq_on_basis_support density
    (fun basis => admissible physical basis.1)
    (branch physical environment Reference original
      (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
        physical.sameWires (Window.resultWord (Nat.le_refl capacity) .numerator) outcome seed))
    (NormalizedVector.invSqrt2 ^ capacity • numericalTarget physical Reference) support
    (fun basis allowed row => supported_column physical separate environment original seed outcome
      basis allowed row)
  refine agrees.trans ?_
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul,
    mul_comm (star (NormalizedVector.invSqrt2 ^ capacity)) (NormalizedVector.invSqrt2 ^ capacity)]


end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Division
