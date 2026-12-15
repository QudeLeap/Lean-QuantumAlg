/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Scheduled.Pair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.PhaseFold
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Aligned.Product

/-! # Exact sparse phase contract for one measured window and its retained suffix -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (witness : Input.Witness capacity scalarWidth)
  (offset : CShape.Value (PointEquality.RawPointShape capacity))
  (branch : originalCompleteBranch scalarWidth)

private def SparseOriginalOneWindowPhase (external : Reference.Index) : Prop :=
  let ctx := chronologicalRetainedContext base capacity scalarWidth empty
  let ref := PairedExecutionReference scalarWidth Reference
  let total := Nat.add scalarWidth 4
  let window := pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services
  let step := pairedFedWindow base capacity scalarWidth empty params within odd nontrivial
    services environment Reference
  let domain := pairedWindowClearDomain base capacity scalarWidth empty params within odd
    nontrivial services Reference
  let mask := PairedMeasuredOutcome base capacity scalarWidth empty params within odd
    nontrivial services
  let finite := pairedMeasuredOutcomeFinite base capacity scalarWidth empty params within odd
    nontrivial services
  let one := sparse_certified_fed_step base capacity scalarWidth empty params within odd
    nontrivial services environment witness.curve.field Reference
  let labels := sparsePairedSuffixLabel base capacity scalarWidth empty witness offset Reference
    branch external
  let phases := sparsePairedSuffixPhase base capacity scalarWidth empty branch
  let legal := SparsePaidSuffixStore base capacity scalarWidth empty params within odd nontrivial
    witness offset
  let amplitude := fun index (_ : mask index) => Inputs.originalPointWordAmplitude capacity
  @OneWindowPhase total ctx BitWord.model services window ref step domain mask finite one labels
    phases legal amplitude

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
