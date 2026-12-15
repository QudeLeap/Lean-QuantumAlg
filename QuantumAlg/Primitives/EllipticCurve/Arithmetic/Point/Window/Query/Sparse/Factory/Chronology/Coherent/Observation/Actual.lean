/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Feed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Trace.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Run

/-! # A measured pullback and an exact reference trace for the one actual sparse sequence -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma path_cast_pullback {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {first second : Circuit model ctx ctx true} (same : first = second)
    (Reference : Register) (History : Type) [Fintype History]
    (fed : State ctx Reference (model.HiddenState × History) →
      State ctx Reference (model.HiddenState × (History × first.Path)))
    (pulls : PullsBack fed) :
    PullsBack (fun source => cast (congrArg
      (fun code => State ctx Reference (model.HiddenState × (History × code.Path))) same)
      (fed source)) := by
  cases same
  exact pulls

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)

private lemma actual_window_list_reference_trace (spec : ModulusSpec capacity)
    (indices : List (WindowIndex (scalarWidth + 4))) :
    WindowReferenceTrace environment (sequenceCode (pairedWindowCode base capacity scalarWidth empty
      params within odd nontrivial services) indices) := by
  induction indices with
  | nil =>
      intro Reference Frame History _ state
      exact Circuit.execute_forgetReferenceFrame
        (Circuit.id (model := Call.Control.model services) (allowAllocation := false)
          (chronologicalRetainedContext base capacity scalarWidth empty)) environment state
  | cons index rest tail =>
      exact window_reference_trace_seq environment
        (chronological_window_reference_trace (params := params) (capacity := capacity)
          services environment base scalarWidth empty within odd nontrivial spec index) tail

variable (Reference : Register)

private lemma paired_fed_window_pullback (index : WindowIndex (scalarWidth + 4))
    (History : Type) [Fintype History] :
    PullsBack (pairedFedWindow base capacity scalarWidth empty params within odd nontrivial
      services environment Reference index History) := by
  let position := positionForWindowIndex index
  let ordered := chronologicalIndex (scalarWidth + 4) position
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial ordered
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd
    nontrivial ordered
  let scratch := chronologicalScratch base capacity scalarWidth empty
  let coordinates := chronologicalCutCoordinates capacity position
  have source := raw_fed_window_pullback (S := PairedWindowSource (scalarWidth + 4))
    (before := windowSourceStart position) (later := windowSourceLater position)
    bank ports scratch coordinates services environment Reference (History := History)
  have same := paired_window_code_at base capacity scalarWidth empty params within odd
    nontrivial services index
  exact path_cast_pullback same (PairedExecutionReference scalarWidth Reference) History
    (pairedFedAt base capacity scalarWidth empty params within odd nontrivial services
      environment Reference (History := History) · position) source

private lemma actual_window_list_source_pullback (indices : List (WindowIndex (scalarWidth + 4)))
    (History : Type) [Fintype History] :
    let code := pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
      services
    let fed := pairedFedWindow base capacity scalarWidth empty params within odd nontrivial
      services environment Reference
    PullsBack (fedWindowSequence code environment (PairedExecutionReference scalarWidth Reference)
      fed indices History) :=
  fed_window_sequence_pullback _ environment (PairedExecutionReference scalarWidth Reference) _
    (paired_fed_window_pullback base capacity scalarWidth empty params within odd nontrivial
      services environment Reference) indices History

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
