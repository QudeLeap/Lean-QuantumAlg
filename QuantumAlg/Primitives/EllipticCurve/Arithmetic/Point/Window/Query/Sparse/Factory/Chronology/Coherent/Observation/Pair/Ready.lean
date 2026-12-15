/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Labels
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Observed.Steps
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.FullInitialPair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.GoodFiber
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Fourier
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.ReservedStore

/-! # The whole paid schedule is ready on each normalized pair-span test of its own record -/

namespace QuantumAlg.EllipticCurve

open FullRange.FreeWidth (BranchIndex)
open ClassicalRoutines.EllipticCurve.Input (Witness)
open ClassicalRoutines.EllipticCurve.PointEquality (RawPointShape)
open PrimeFieldShortWeierstrass.Arithmetic.Sparse (Parameters modulus width)
open PrimeFieldShortWeierstrass.Arithmetic.Point
open Window.Source (originalCompleteBranch rawOffsetDomain)
open Window.Sampling (schedule)
open Window.Query.Sparse.Source

noncomputable section

private def observation_pair_register_index (physical source : Register)
    (basis : physical.Index) (branch : source.Index) : (physical.prod source).Index :=
  @Prod.mk physical.Index source.Index basis branch

private def observation_pair_branch_admissible {Branch Ref : Type}
    (admissible : Finset Branch) (row : Branch × Ref) : Prop :=
  (@Prod.fst Branch Ref row) ∈ admissible

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Parameters)
  (within : width params ≤ capacity)
  (odd : modulus params % 2 = 1)
  (nontrivial : 1 < modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (witness : Witness capacity scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (original : OriginalPairedRecord base capacity scalarWidth empty services (History := History))

private abbrev actualObservationOffset : CShape.Value (RawPointShape capacity) :=
  original.1.read (originalStoredOffset base capacity scalarWidth empty)

private abbrev actualObservationRecord :=
  reserved_observation_input (model := Call.Control.model services) 2
    (observationReserveCount scalarWidth) original

private abbrev SparseObservationRegister :=
  (chronologicalRetainedContext base capacity scalarWidth empty).register.prod
    (PairedExecutionReference scalarWidth Reference)

private abbrev actualObservationPairBasis
    (row : BranchIndex (scalarWidth + 4) Reference) :
    (SparseObservationRegister base capacity scalarWidth empty Reference).Index :=
  let physical := (chronologicalRetainedContext base capacity scalarWidth empty).register
  let source := PairedExecutionReference scalarWidth Reference
  let pair := @observation_pair_register_index physical source
  let reserved := @reservedObservationBasis base capacity scalarWidth empty original.1
  @pair reserved row

private def SparseObservationOffsetLegal : Prop :=
  @rawOffsetDomain capacity scalarWidth witness
    (@actualObservationOffset base capacity scalarWidth empty services History original)

private def observation_admissible_branches_at_offset :
    Finset (originalCompleteBranch scalarWidth) :=
  let offset := @actualObservationOffset base capacity scalarWidth empty services History original
  @actualAdmissibleBranches capacity scalarWidth witness offset

private def SparseObservationAdmissible (row : BranchIndex (scalarWidth + 4) Reference) : Prop :=
  let admitted := @observation_admissible_branches_at_offset base capacity scalarWidth empty
    services witness History original
  @observation_pair_branch_admissible (originalCompleteBranch scalarWidth) Reference.Index
    admitted row

private def SparseObservationPairTestSupport
    (left right : BranchIndex (Nat.add scalarWidth 4) Reference)
    (test : NormalizedVector (SparseObservationRegister base capacity scalarWidth empty
      Reference)) : Prop :=
  let basis := @actualObservationPairBasis base capacity scalarWidth empty services Reference
    History original
  @TestSupportedOnPair (SparseObservationRegister base capacity scalarWidth empty Reference)
    test (basis left) (basis right)

private def actual_sparse_initial_pair_test
    (left right : BranchIndex (Nat.add scalarWidth 4) Reference)
    (legal : @SparseObservationOffsetLegal base capacity scalarWidth empty services witness
      History original)
    (goodLeft : @SparseObservationAdmissible base capacity scalarWidth empty services Reference
      witness History original left)
    (goodRight : @SparseObservationAdmissible base capacity scalarWidth empty services Reference
      witness History original right) :=
  let offset := @actualObservationOffset base capacity scalarWidth empty services History original
  let allowed := @actual_good_branch_event capacity scalarWidth witness offset
  let leftGood := allowed left.1 goodLeft
  let rightGood := allowed right.1 goodRight
  let initial := actual_full_initial_pair_support base capacity scalarWidth empty params within
    odd nontrivial services Reference witness original
  initial left.1 right.1 left.2 right.2 legal leftGood rightGood

private def sparse_measured_test_input
    (test : NormalizedVector (SparseObservationRegister base capacity scalarWidth empty
      Reference)) :=
  let record := @actualObservationRecord base capacity scalarWidth empty services History original
  @ExecutionState.ofValue _ _ _ (Classical.decEq _) record (DensityOperator.ofPure test)

private def actual_sparse_pair_ready
    (offset : CShape.Value (RawPointShape capacity))
    (left right : BranchIndex (Nat.add scalarWidth 4) Reference)
    (firstColumn : SparseOriginalOneWindowPhase base capacity scalarWidth empty params within
      odd nontrivial services environment Reference witness offset left.1 left.2)
    (lastColumn : SparseOriginalOneWindowPhase base capacity scalarWidth empty params within
      odd nontrivial services environment Reference witness offset right.1 right.2)
    (test : NormalizedVector (SparseObservationRegister base capacity scalarWidth empty
      Reference)) :=
  let indices := schedule (Nat.add scalarWidth 4)
  let start := @sparse_measured_test_input base capacity scalarWidth empty services Reference
    History historyFinite original test
  let domain := sparse_pair_domain_from_paid_steps base capacity scalarWidth empty params within
    odd nontrivial services environment Reference witness offset left.1 right.1 left.2 right.2
    firstColumn lastColumn
  let label := sparsePairedSuffixLabel base capacity scalarWidth empty witness offset Reference
  let legal := SparsePaidSuffixStore base capacity scalarWidth empty params within odd nontrivial
    witness offset indices
  fun (supported : SupportedPairRecords start (label left.1 left.2 indices)
      (label right.1 right.2 indices) (fun entry => legal entry.1)) =>
    domain indices _ start supported

section ScheduledTestAdmission

variable
    (left right : BranchIndex (Nat.add scalarWidth 4) Reference)
    (legal : @SparseObservationOffsetLegal base capacity scalarWidth empty services witness
      History original)
    (goodLeft : @SparseObservationAdmissible base capacity scalarWidth empty services Reference
      witness History original left)
    (goodRight : @SparseObservationAdmissible base capacity scalarWidth empty services Reference
      witness History original right)
    (steps : SparseObservedColumnSteps base capacity scalarWidth empty params within odd nontrivial
      services environment Reference witness
      (actualObservationOffset base capacity scalarWidth empty services original))
    (initialStore : ReservedObservationInitialStore base capacity scalarWidth empty params
      within odd nontrivial witness original.1)
    (test : NormalizedVector (SparseObservationRegister base capacity scalarWidth empty
      Reference))
    (supported : @SparseObservationPairTestSupport base capacity scalarWidth empty services
      Reference History original left right test)

private def sparse_actual_pair_admission :=
  let initial := @actual_sparse_initial_pair_test base capacity scalarWidth empty params within
    odd nontrivial services Reference witness History historyFinite original left right legal
    goodLeft goodRight
  let offset := @actualObservationOffset base capacity scalarWidth empty services History original
  let allowed := @actual_good_branch_event capacity scalarWidth witness offset
  let firstColumn := steps left.1 (allowed left.1 goodLeft) left.2
  let lastColumn := steps right.1 (allowed right.1 goodRight) right.2
  let admission := actual_sparse_pair_ready base capacity scalarWidth empty params within odd
    nontrivial services environment Reference witness original offset left right firstColumn
    lastColumn
  admission test (initial test initialStore supported).down

end ScheduledTestAdmission

end

end QuantumAlg.EllipticCurve
