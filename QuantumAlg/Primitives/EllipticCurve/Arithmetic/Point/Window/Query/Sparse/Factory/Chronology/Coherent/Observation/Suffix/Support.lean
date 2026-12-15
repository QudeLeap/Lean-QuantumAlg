/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Scheduled.Pair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.ReachablePair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.LabelSupport
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paired.At

/-! # Every actual chronological reset acts on two supported clear affine labels -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))

private lemma retained_chronological_ports_on_bank
    (position : ChronologicalPosition scalarWidth) :
    let width := Nat.add scalarWidth 4
    let index := chronologicalIndex width position
    let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
      nontrivial index
    let ports := chronologicalPorts base capacity scalarWidth empty params within odd
      nontrivial index
    ∀ bit, ports.wires bit = commonWindowWire bank bit :=
  fun _ => rfl

variable (services : ClassicalOracleModel) (Reference : Register)
  (witness : Input.Witness capacity scalarWidth)
  (offset : CShape.Value (PointEquality.RawPointShape capacity))
  (left right : originalCompleteBranch scalarWidth) (first last : Reference.Index)

private abbrev SuffixSupportHistory (oracles : ClassicalOracleModel) (H : Type) : Type :=
  Prod (ClassicalOracleModel.HiddenState oracles) H

private abbrev SuffixSupportRecord (ctx : RuntimeCtx .quantum)
    (oracles : ClassicalOracleModel) (H : Type) : Type :=
  Prod (Store ctx) (SuffixSupportHistory oracles H)

@[instance_reducible]
private def suffixSupportHistoryFinite (oracles : ClassicalOracleModel) (H : Type)
    [finite : Fintype H] : Fintype (SuffixSupportHistory oracles H) :=
  @instFintypeProd (ClassicalOracleModel.HiddenState oracles) H
    (ClassicalOracleModel.stateFintype oracles) finite

@[instance_reducible]
private def suffixSupportRecordFinite (ctx : RuntimeCtx .quantum)
    (oracles : ClassicalOracleModel) (H : Type) [finite : Fintype H] :
    Fintype (SuffixSupportRecord ctx oracles H) :=
  @instFintypeProd (Store ctx) (SuffixSupportHistory oracles H) inferInstance
    (@suffixSupportHistoryFinite oracles H finite)

private abbrev suffixSupportRegister (ctx : RuntimeCtx .quantum) (s : Nat) (R : Register) :
    Register :=
  Register.prod (@RuntimeCtx.register .quantum ctx) (PairedExecutionReference s R)

private def SparsePairSuffixSupport (indices : List (WindowIndex (Nat.add scalarWidth 4)))
    (History : Type) [finite : Fintype History]
    (state : State (chronologicalRetainedContext base capacity scalarWidth empty)
      (PairedExecutionReference scalarWidth Reference) (services.HiddenState × History)) :
    Prop :=
  let ctx := chronologicalRetainedContext base capacity scalarWidth empty
  let record := SuffixSupportRecord ctx services History
  let recordFinite := @suffixSupportRecordFinite ctx services History finite
  let register := suffixSupportRegister ctx scalarWidth Reference
  let label := sparsePairedSuffixLabel base capacity scalarWidth empty witness offset Reference
  let legal := SparsePaidSuffixStore base capacity scalarWidth empty params within odd nontrivial
    witness offset indices
  @SupportedPairRecords record recordFinite register state (label left first indices)
    (label right last indices) (fun entry => legal entry.1)

private lemma sparse_pair_suffix_clear
    (position : ChronologicalPosition scalarWidth)
    (indices : List (WindowIndex (Nat.add scalarWidth 4)))
    (History : Type) [finite : Fintype History]
    (state : State (chronologicalRetainedContext base capacity scalarWidth empty)
      (PairedExecutionReference scalarWidth Reference) (services.HiddenState × History))
    (supported : SparsePairSuffixSupport base capacity scalarWidth empty params within odd
      nontrivial services Reference witness offset left right first last indices History state) :
    @PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial services
      Reference History finite state position :=
  let processed := @consumedWindows _ indices
  let width := Nat.add scalarWidth 4
  let index := chronologicalIndex width position
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial index
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd nontrivial
    index
  let positions := retained_chronological_ports_on_bank base capacity scalarWidth empty params
    within odd nontrivial position
  @paired_chronological_window_clear params capacity _ _ _ width scalarWidth _ bank ports
    positions witness offset Reference processed left right first last
    (SuffixSupportHistory services History) (@suffixSupportHistoryFinite services History finite)
    state supported.1

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
