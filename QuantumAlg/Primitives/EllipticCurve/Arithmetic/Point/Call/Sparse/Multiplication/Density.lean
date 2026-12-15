/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Columns
import all QuantumAlg.Core.Base.State.Density.BasisSupport

/-!
# Independent multiplication matrices preserving every cross-sector and Reference coherence

The target replaces only the full Y word by its independent modular product
when the original N bit is true. False N retains arbitrary complete binary
payloads. The domain records the original ordinary coprime field input or
the existing inactive scratch invariants, with no supplied execution law.
Each actual reset outcome has the same operator column before the full
density statement is formed, retaining all off-diagonal sector terms.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup Call Call.Sparse

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx)

private def numericalLabel (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (state : Window.Raw capacity) :
    Window.Raw capacity :=
  if (Frame.normalBit capacity).get state.1 then
    resultSetConstant (Window.resultWord (Nat.le_refl capacity) .numerator)
      (product params within (Frame.work2 state.1) (Frame.numerator state.1)) state
  else state

private lemma numericalLabel_enable
    (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (positive : 0 < capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (state : Window.Raw capacity) :
    numericalLabel params within (Window.Enable.step capacity stream width bounded state) =
      Window.Enable.step capacity stream width bounded (numericalLabel params within state) := by
  have fullX : Frame.work2
      (Window.Enable.step capacity stream width bounded state).1 = Frame.work2 state.1 :=
    enabled_word capacity positive stream width bounded state .work2
  have fullY : Frame.numerator
      (Window.Enable.step capacity stream width bounded state).1 = Frame.numerator state.1 :=
    enabled_word capacity positive stream width bounded state .numerator
  unfold numericalLabel
  rw [enabled_normal]
  split_ifs
  · rw [fullX, fullY, ← toggle_word capacity positive .numerator]
  · rfl

private lemma numericalLabel_seeded
    (data : Division.OrdinaryInput params capacity) (selected : data.flags.2.1 = true)
    (tail : Window.Address × Window.Extra capacity) :
    numericalLabel params data.within (data.seed, tail) =
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
        data.intrinsicWithin data.input (product params data.within data.input data.numerator)
        data.flags, tail) := by
  have normal : (Frame.normalBit capacity).get data.seed = true :=
    (congrArg (fun controls : Frame.Controls => controls.2.1)
      (Inversion.Normal.Readout.seeded_flags (Arithmetic.Sparse.modulus params) capacity
        data.intrinsicWithin data.input data.numerator data.flags)).trans selected
  have fullX : Frame.work2 data.seed = data.input :=
    Inversion.Normal.Readout.seeded_work2 (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags
  have fullY : Frame.numerator data.seed = data.numerator :=
    Inversion.Normal.Readout.seeded_numerator (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.input data.numerator data.flags
  simp only [numericalLabel, normal]
  rw [fullX, fullY]
  dsimp only [Division.OrdinaryInput.seed]
  rw [Inversion.Normal.Readout.seeded_window_setNumerator]
  exact ite_eq_left True.intro

private lemma numericalLabel_ordinary
    (data : Division.OrdinaryInput params capacity) (selected : data.flags.2.1 = true)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (tail : Window.Address × Window.Extra capacity) :
    numericalLabel params data.within
        (Window.Enable.step capacity stream width bounded (data.seed, tail)) =
      Window.Enable.step capacity stream width bounded
        (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
          data.intrinsicWithin data.input
          (product params data.within data.input data.numerator) data.flags, tail) := by
  rw [numericalLabel_enable params data.within data.capacity_pos,
    numericalLabel_seeded data selected]

private def numericalDomain (state : Window.Raw capacity) : Prop :=
  (∃ (data : Division.OrdinaryInput params capacity)
      (tail : Window.Address × Window.Extra capacity),
    data.flags.2.1 = true ∧
      state = Window.Enable.step capacity physical.stream physical.width physical.widthBound
        (data.seed, tail)) ∨
  (Frame.work1 state.1 = 0 ∧ Phase.Sparse.FlagsClean state.1 ∧
    (Frame.normalBit capacity).get state.1 = false ∧
    Inversion.SelectedCleanPool physical.inversionWithin
      (Window.Enable.step capacity physical.stream physical.width physical.widthBound state).1 ∧
    (Window.Enable.step capacity physical.stream physical.width
      physical.widthBound state).1.1.1.1.control = false)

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
    (fun input =>
      (Division.vector physical (numericalLabel params physical.within input.1) input.2) row)
    (fun _ => 0)

private lemma target_column (Reference : Register) (state : Window.Raw capacity)
    (reference : Reference.Index) (row : (ctx.register.prod Reference).Index) :
    numericalTarget physical Reference row
        (measuredEncodedBasis (QubitLayout.canonical _) physical.sameWires state, reference) =
      (Division.vector physical (numericalLabel params physical.within state) reference) row :=
  (jointBasis_injective physical Reference).extend_apply _ _ (state, reference)

private lemma numerical_domain_reference
    {services : ClassicalOracleModel} {History : Type}
    (state : Window.Raw capacity) (domain : numericalDomain physical state)
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (seed : Window.Raw capacity) (outcome : Fin (2 ^ capacity))
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (branch physical environment Reference original
        (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
          physical.sameWires (Window.resultWord (Nat.le_refl capacity) .numerator) outcome seed))
      (Division.vector physical state reference) =
      NormalizedVector.invSqrt2 ^ capacity •
        Division.vector physical (numericalLabel params physical.within state) reference := by
  rcases domain with ordinary | inactive
  · obtain ⟨data, tail, normal, rfl⟩ := ordinary
    rw [numericalLabel_ordinary data normal physical.stream physical.width physical.widthBound]
    exact sparse_multiplication_active_branch_reference physical data normal tail separate
      environment original seed outcome reference
  · rcases inactive with ⟨cleanA, flags, normal, pool, control⟩
    simp only [numericalLabel, normal, Bool.false_eq_true, ite_false]
    exact sparse_multiplication_inactive_branch_reference physical state cleanA flags normal
      pool control separate environment original seed outcome reference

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
  have action := numerical_domain_reference physical state domain separate environment
    original seed outcome reference
  have column := congrArg (fun value : HilbertVector (ctx.register.prod Reference) => value row)
    action
  simpa only [Division.vector, HilbertOperator.applyVec_ket, PiLp.smul_apply, smul_eq_mul]
    using column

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
end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
