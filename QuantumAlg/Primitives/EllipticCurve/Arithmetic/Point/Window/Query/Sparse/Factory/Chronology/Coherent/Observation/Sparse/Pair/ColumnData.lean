/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Ready
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Mask.Amplitude
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Phase.Ends
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Readout

/-! # Placement of a good paid row at the initial and terminal observation labels -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma real_column_at_initial_basis {R : Register}
    (operator : HilbertOperator R) {literal original last terminal : R.Index}
    {before after amplitude phase : ℂ}
    (basis : literal = original) (returned : last = terminal)
    (initial : before = 1) (weight : amplitude = phase)
    (column : ColumnPhaseLaw operator original last amplitude before after) :
    ColumnPhaseLaw operator literal terminal phase 1 after := by
  cases basis
  cases returned
  cases initial
  cases weight
  exact column

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (witness : Input.Witness capacity scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (original : OriginalPairedRecord base capacity scalarWidth empty services (History := History))

private def SparseObservationBasisAgreement (row : BranchIndex (Nat.add scalarWidth 4) Reference) :
    Prop :=
  let offset := @actualObservationOffset base capacity scalarWidth empty services History original
  let basis := @actualObservationPairBasis base capacity scalarWidth empty services Reference
    History original row
  let label := sparsePairedSuffixLabel base capacity scalarWidth empty witness offset Reference
  basis = label row.1 row.2 (schedule (Nat.add scalarWidth 4))

omit historyFinite in
private lemma sparse_observation_basis_agrees (row : BranchIndex (Nat.add scalarWidth 4) Reference)
    (legal : @SparseObservationOffsetLegal base capacity scalarWidth empty services witness
      History original)
    (good : @originalFirstGoodEvent capacity scalarWidth witness
      (@actualObservationOffset base capacity scalarWidth empty services History original)
      row.1 = true) :
    @SparseObservationBasisAgreement base capacity scalarWidth empty services Reference
      witness History original row := by
  dsimp only [SparseObservationBasisAgreement, sparsePairedSuffixLabel]
  exact (retained_initial_pair_label base capacity scalarWidth empty witness Reference
    original.1 row.1 row.2 legal good).down

private def sparse_observation_terminal_label
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (row : BranchIndex (Nat.add scalarWidth 4) Reference) :=
  let label := pointBranchLabel (retained_factory_point_wires base capacity scalarWidth empty)
    witness offset Reference
  PLift.up (congrArg (fun steps => label steps row.1 row.2)
    (terminal_suffix_consumed (Nat.add scalarWidth 4)))

private def statement_of_lifted_proof {P : Prop} (_ : PLift P) : Prop :=
  P

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
