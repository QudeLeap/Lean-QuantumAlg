/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Density
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber.Path

/-! # Complete numerical CQ blocks of the actual fixed sparse multiplication call. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup Call Call.Sparse

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx)

open scoped BigOperators
local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition
private lemma reindex_sandwich {Outcomes Paths Label : Type} {R : Register}
    [Fintype Outcomes] [Fintype Paths] [DecidableEq Label]
    (coordinates : Outcomes ≃ Paths)
    (record : Paths → Label) (returned : Label) (operator : Paths → HilbertOperator R)
    (matrix result : HilbertOperator R)
    (actual : ∀ outcome, operator (coordinates outcome) * matrix *
      (operator (coordinates outcome)).conjTranspose = result) :
    (∑ path, if record path = returned then
      operator path * matrix * (operator path).conjTranspose else 0) =
      ∑ outcome, if record (coordinates outcome) = returned then result else 0 := by
  calc
    _ = ∑ outcome, if record (coordinates outcome) = returned then
        operator (coordinates outcome) * matrix *
          (operator (coordinates outcome)).conjTranspose else 0 :=
      (Equiv.sum_comp coordinates _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro outcome _
      by_cases chosen : record (coordinates outcome) = returned
      · simp only [ite_eq_left chosen]
        exact actual outcome
      · simp only [ite_eq_right chosen]

private def outcomePath {services : ClassicalOracleModel} (seed : Window.Raw capacity)
    (outcome : Fin (2 ^ capacity)) : ResetOutcome (services := services) physical.frame :=
  physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
    physical.sameWires (Window.resultWord (Nat.le_refl capacity) .numerator) outcome seed
private def returnedRecord {services : ClassicalOracleModel} {History : Type}
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) :
    Blocks.Returned (services := services) physical .multiplication History :=
  Record.stageCompleteRecord (services := services) physical.frame
    (Blocks.head (services := services) physical .multiplication)
    (Blocks.last (services := services) physical .multiplication)
    (physical.beforeRecord (services := services) .multiplication)
    (physical.tailRecord (services := services) .multiplication) original path
private def pathOperator {services : ClassicalOracleModel} {History : Type}
    (environment : (Control.model services).Environment) (Reference : Register)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) :
    HilbertOperator (ctx.register.prod Reference) :=
  branch (services := services) (History := History) physical environment Reference original path

private lemma numerical_fiber {services : ClassicalOracleModel} {History : Type}
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment) {Reference : Register}
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (density : DensityOperator (ctx.register.prod Reference))
    (support : ∀ basis, ¬admissible physical basis.1 → density.matrix basis basis = 0)
    (returned : Blocks.Returned (services := services) physical .multiplication History)
    (seed : Window.Raw capacity) :
    (∑ path : ResetOutcome (services := services) physical.frame,
      if returnedRecord physical original path = returned then
        pathOperator physical environment Reference original path * density.matrix *
          (pathOperator physical environment Reference original path).conjTranspose
      else 0) =
      ∑ outcome : Fin (2 ^ capacity),
        if returnedRecord physical original (outcomePath physical seed outcome) = returned then
          let target := numericalTarget physical Reference
          (NormalizedVector.invSqrt2 ^ capacity * star (NormalizedVector.invSqrt2 ^ capacity)) •
            (target * density.matrix * target.conjTranspose)
        else 0 := by
  have bijective : Function.Bijective (outcomePath (services := services) physical seed) :=
    namedResultPath_bijective (QubitLayout.canonical _) physical.sameWires
      (Window.resultWord (Nat.le_refl capacity) .numerator)
      (Window.resultWord_distinct (Nat.le_refl capacity) .numerator) physical.results.output seed
  exact reindex_sandwich (Equiv.ofBijective (outcomePath physical seed) bijective)
    (returnedRecord physical original) returned
    (pathOperator physical environment Reference original)
    density.matrix
    ((NormalizedVector.invSqrt2 ^ capacity * star (NormalizedVector.invSqrt2 ^ capacity)) •
      (numericalTarget physical Reference * density.matrix *
        (numericalTarget physical Reference).conjTranspose))
    (fun outcome => branch_density (services := services) physical separate environment
      original seed
      outcome density support)

lemma code_execute_numerical {services : ClassicalOracleModel} {History : Type} [Fintype History]
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment) {Reference : Register}
    (state : State ctx Reference (services.HiddenState × History))
    (support : ∀ original basis, ¬admissible physical basis.1 →
      (state.block original).matrix basis basis = 0)
    (returned : Blocks.Returned (services := services) physical .multiplication History)
    (seed : Window.Raw capacity) :
    (((physical.code (services := services) .multiplication).execute environment Reference
      state).block returned).matrix =
      ∑ original : Record.StageInput (ctx := ctx) (services := services) History,
        ∑ outcome : Fin (2 ^ capacity),
          if Record.stageCompleteRecord (services := services) physical.frame (Blocks.head
            (services := services) physical .multiplication)
              (Blocks.last (services := services) physical .multiplication) (physical.beforeRecord
                (services := services) .multiplication)
              (physical.tailRecord (services := services) .multiplication) original
              (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
                physical.sameWires (Window.resultWord (Nat.le_refl capacity) .numerator)
                outcome seed) = returned then
            let target := numericalTarget physical Reference
            (NormalizedVector.invSqrt2 ^ capacity * star (NormalizedVector.invSqrt2 ^ capacity)) •
              (target * (state.block original).matrix * target.conjTranspose)
          else 0 := by
  have actual := Blocks.actual_code_blocks (services := services) physical separate .multiplication
    environment Reference state returned
  refine actual.trans ?_
  apply Finset.sum_congr rfl
  intro original _
  exact numerical_fiber physical separate environment original (state.block original)
    (support original) returned seed

end
end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
