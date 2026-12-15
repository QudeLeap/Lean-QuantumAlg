/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference

/-! # Actual input query columns at their complete calculated raw target -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section

/-- A pure raw-label equality transports the same actual operator column. -/
private lemma target_basisAction_transport {R : Register} {Data : Type}
    (label : Data → R.Index) {operator : HilbertOperator R} {coefficient : ℂ}
    {initial final target : Data} (equal : final = target)
    (action : HilbertOperator.BasisAction (R := R) (Index := Unit) operator coefficient
      (fun _ => label initial) (fun _ => label final)) :
    HilbertOperator.applyVec operator (NormalizedVector.ket (R := R) (label initial)).vec =
      coefficient • (NormalizedVector.ket (R := R) (label target)).vec := by
  cases equal
  exact action ()

/-- The actual seeded input query consumes storage and its pure computed raw target. -/
lemma input_seeded_target_column (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Query.Sparse.Inputs capacity ctx)
    (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3) (store : Store ctx)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) (reference : Reference.Index)
    (path : source.Outcome (services := services) occurrence)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    (storage : RuntimeTable.CycleStorage (source.parameters occurrence) store
      (Arithmetic.Sparse.modulus params))
    (target : Raw capacity)
    (equal : (queryStages params within source.stream source.highRemaining source.lowWidth
      source.bounded source.fits
      (RuntimeTable.storedWordTable (source.parameters occurrence) store) occurrence
      (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        input numerator flags address)).2.2 = target) :
    HilbertOperator.applyVec
      (source.operator params within occurrence environment Reference store path)
      (encodedReferenceVector (Data := Raw capacity) (encoding := encoding capacity)
        (ctx := ctx) (QubitLayout.canonical _) source.sameWires
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
          input numerator flags address) (Reference := Reference) reference) =
      RuntimeTable.paidScaledVector capacity (
        encodedReferenceVector (Data := Raw capacity) (encoding := encoding capacity)
          (ctx := ctx) (QubitLayout.canonical _) source.sameWires target
          (Reference := Reference) reference) := by
  have action := input_seeded_query_column params within source occurrence ordinary store
    environment Reference reference path seedWithin input numerator flags address
      inputBound numeratorBound storage
  exact target_basisAction_transport (R := ctx.register.prod Reference)
    (fun state : Raw capacity =>
      (measuredEncodedBasis (Data := Raw capacity) (encoding := encoding capacity)
        (ctx := ctx) (QubitLayout.canonical (encoding capacity).width) source.sameWires state,
        reference)) equal action

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
