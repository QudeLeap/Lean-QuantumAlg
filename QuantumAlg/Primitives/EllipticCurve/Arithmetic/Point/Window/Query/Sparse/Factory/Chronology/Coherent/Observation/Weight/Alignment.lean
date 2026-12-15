/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Preparation.FullRange
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Actual
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Initial

/-! # The actual complete sparse schedule agrees with the prepared paired-source execution -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local instance] Classical.decEq

private lemma single_record_event_weight {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind}
    (code : Circuit model pre post true) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (event : Store post → Bool)
    (record : Store pre × (model.HiddenState × History))
    (input : DensityOperator (pre.register.prod Reference)) :
    let singleton := @ExecutionState.ofValue _ _ _ (Classical.decEq _) record input
    (code.execute environment Reference singleton).effectWeight
      (fun returned => recordEventEffect _ event returned.1) =
    (code.effectPullback environment Reference
      (fun returned => recordEventEffect _ event returned.1) record).weight input := by
  intro singleton
  exact (Circuit.effectWeight_execute code environment Reference singleton
    (fun returned => recordEventEffect _ event returned.1)).trans
    (ExecutionState.effectWeight_ofValue_decision (Classical.decEq _) record input _)

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register)
  {History : Type} [Fintype History]
  (record : Store (chronologicalRetainedContext base capacity scalarWidth empty) ×
    (services.HiddenState × History))
  (basis : (chronologicalRetainedContext base capacity scalarWidth empty).register.Index)
  (event : Store (chronologicalRetainedContext base capacity scalarWidth empty) → Bool)

private abbrev sparseLiteralSchedule :=
  sequenceCode (pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services) (schedule (scalarWidth + 4))

private abbrev sparseFedSchedule :
    RetainedPairedState base capacity scalarWidth empty services Reference History →
      PairedWindowOutput base capacity scalarWidth empty services Reference History
        (sparseLiteralSchedule base capacity scalarWidth empty params within odd nontrivial
          services) :=
  fedWindowSequence (pairedWindowCode base capacity scalarWidth empty params within odd
    nontrivial services) environment (PairedExecutionReference scalarWidth Reference)
    (pairedFedWindow base capacity scalarWidth empty params within odd
      nontrivial services environment Reference) (schedule (scalarWidth + 4)) History

private def sparseOriginalWeight (reference : NormalizedVector Reference) : ℝ :=
  let code := sparseLiteralSchedule base capacity scalarWidth empty params within odd nontrivial
    services
  (code.effectPullback environment Reference
    (fun returned => recordEventEffect _ event returned.1) record).weight
      (DensityOperator.ofPure (NormalizedVector.prodTensor (NormalizedVector.ket basis) reference))

private lemma sparse_fed_prepared_record (reference : NormalizedVector Reference) :
    let code := sparseLiteralSchedule base capacity scalarWidth empty params within odd nontrivial
      services
    sparseFedSchedule base capacity scalarWidth empty params within odd nontrivial services
      environment Reference (purePairedRecord record basis (fullRangePairedState (scalarWidth + 4))
        reference) =
      code.execute environment (PairedExecutionReference scalarWidth Reference)
        (pairedZeroRecord (scalarWidth := scalarWidth) record basis reference) := by
  intro code
  let zero := pairedZeroRecord (scalarWidth := scalarWidth) record basis reference
  have supported := source_initial_zero_of_pure (scalarWidth := scalarWidth)
    record basis reference
  have actual := actual_paired_prepared_schedule base capacity scalarWidth empty params within odd
    nontrivial services environment Reference History zero supported
  unfold FedSequenceAgrees executeWindowSequence at actual
  have prepared := paired_initial_record_prepared (scalarWidth := scalarWidth) record basis
    reference
  have transported := congrArg (sparseFedSchedule base capacity scalarWidth empty params within
    odd nontrivial services environment Reference) prepared
  exact transported.symm.trans actual

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
