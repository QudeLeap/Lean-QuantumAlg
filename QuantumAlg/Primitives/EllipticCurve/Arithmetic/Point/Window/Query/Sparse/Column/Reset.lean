/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Named
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber.Path
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Paths
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Labels

/-! # Complete reset paths and their action on supported reference kets -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section

namespace Query.Sparse.Inputs
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (input : Inputs capacity ctx)
    {services : ClassicalOracleModel}

lemma fullClearedRecord_direct {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1)
    (seed : Raw capacity) (outcome : Fin (2 ^ capacity)) :
    input.fullClearedRecord physical original paths
      (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
        physical.sameWires (resultWord (Nat.le_refl capacity) .numerator) outcome seed) =
      input.clearedDivisionRecord physical original paths seed outcome := rfl

lemma fullClearedOperator_direct {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1)
    (seed : Raw capacity) (outcome : Fin (2 ^ capacity)) :
    input.fullClearedOperator physical environment Reference original paths
      (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
        physical.sameWires (resultWord (Nat.le_refl capacity) .numerator) outcome seed) =
      input.clearedDivisionOperator physical environment Reference original paths seed outcome :=
  rfl

end Query.Sparse.Inputs

namespace Query.Sparse.Source

lemma original_sparse_reset_path_bijective (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx) (seed : Raw capacity) :
    Function.Bijective (fun outcome : Fin (Nat.pow 2 capacity) =>
      physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
        physical.sameWires (resultWord (Nat.le_refl capacity) .numerator) outcome seed) :=
  namedResultPath_bijective (QubitLayout.canonical _) physical.sameWires
    (resultWord (Nat.le_refl capacity) .numerator)
    (resultWord_distinct (Nat.le_refl capacity) .numerator) physical.results.output seed

lemma physical_reference_vector_eq_ket {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (Reference : Register)
    (initial : Raw capacity) (basis : (ctx.register.prod Reference).Index)
    (supported : basis.1 = Seed.basis physical initial) :
    windowReferenceVector physical initial basis.2 =
      (NormalizedVector.ket basis : HilbertVector (ctx.register.prod Reference)) := by
  have basisEquality : basis = (Seed.basis physical initial, basis.2) :=
    Prod.ext supported rfl
  exact congrArg (fun value : (ctx.register.prod Reference).Index =>
    (NormalizedVector.ket value : HilbertVector (ctx.register.prod Reference))) basisEquality.symm

lemma physical_full_reset_action {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx) (input : Inputs capacity ctx)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1)
    (initial seed : Raw capacity) (basis : (ctx.register.prod Reference).Index)
    (supported : basis.1 = Seed.basis physical initial)
    (prediction : HilbertVector (ctx.register.prod Reference))
    (action : ∀ named : Fin (2 ^ capacity),
      HilbertOperator.applyVec
        (input.clearedDivisionOperator physical environment Reference original paths seed named)
        (windowReferenceVector physical initial basis.2) = prediction)
    (outcome : Call.ResetOutcome (services := services) physical.frame) :
    HilbertOperator.applyVec
      (input.fullClearedOperator physical environment Reference original paths outcome)
      (NormalizedVector.ket basis : HilbertVector (ctx.register.prod Reference)) = prediction := by
  classical
  obtain ⟨named, naming⟩ :=
    (original_sparse_reset_path_bijective (services := services) params physical seed).2 outcome
  rw [← naming, input.fullClearedOperator_direct physical environment Reference
    original paths seed named]
  have vector := physical_reference_vector_eq_ket physical Reference initial basis supported
  exact (congrArg (fun value => HilbertOperator.applyVec
    (input.clearedDivisionOperator physical environment Reference original paths seed named)
      value) vector).symm.trans (action named)

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
