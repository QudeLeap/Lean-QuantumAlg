/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Gates.Construction
import all QuantumAlg.Core.Base.Layout.Quantum.Embedding.Composition
import Mathlib.Tactic.FinCases

/-! # The same native CNOT after physical placement of one disjoint interval -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

noncomputable section

private lemma same_layout {count : Nat} {first second : QuantumLayout count}
    (agree : first.wire = second.wire) : first = second := by
  cases first
  cases second
  cases agree
  rfl

private lemma same_signature_placement {signature : QuantumSignature}
    {first second : signature.Placement} (agree : first.layout = second.layout) :
    first = second := by
  cases first
  cases second
  cases agree
  rfl

private lemma lift_occurrence {gates : GateModel} {small large : Nat}
    {source : QuantumLayout small} {target : QuantumLayout large}
    (placement : QuantumLayout.Embedding source target)
    (first : GateModel.Application gates source) (second : GateModel.Application gates target)
    (same : first.occurrence = second.occurrence)
    (positions : ∀ index : Fin (gates.signature first.occurrence.token).systemCount,
      placement.position (first.embedding.position index) =
        second.embedding.position (Fin.cast (congrArg
          (fun occurrence => (gates.signature occurrence.token).systemCount) same) index)) :
    placement.liftOperator first.operator = second.operator := by
  cases first with
  | mk firstOccurrence firstEmbedding =>
    cases second with
    | mk secondOccurrence secondEmbedding =>
      cases same
      change placement.liftOperator (firstEmbedding.liftOperator firstOccurrence.operator) =
        secondEmbedding.liftOperator firstOccurrence.operator
      rw [QuantumLayout.Embedding.embedding_lift_compose]
      have sameEmbedding : firstEmbedding.compose placement = secondEmbedding := by
        apply QuantumLayout.Embedding.embedding_ext
        intro index
        change placement.position (firstEmbedding.position index) =
          secondEmbedding.position index
        simpa only [Fin.cast_eq_self] using positions index
      rw [sameEmbedding]

/-- Physical extension uses the original control wire followed by the original target wire. -/
lemma cnotAt_layoutEmbedding_matrix {small large : Nat}
    {source : QuantumLayout small} {target : QuantumLayout large}
    (placement : QuantumLayout.Embedding source target) (oracles : OracleModel)
    (control output : Fin small) (different : control ≠ output)
    (controlQubit : (source.wire control).dimension = 2)
    (targetQubit : (source.wire output).dimension = 2)
    (environment : oracles.Interpretation) :
    placement.liftOperator
      ((Gate.cnotAt source oracles control output different controlQubit targetQubit).matrix
        environment) =
      (Gate.cnotAt target oracles (placement.position control) (placement.position output)
        (fun equal => different (placement.position.injective equal))
        ((congrArg QuantumWire.dimension (placement.wire_eq control)).trans controlQubit)
        ((congrArg QuantumWire.dimension (placement.wire_eq output)).trans targetQubit)).matrix
          environment := by
  let localGate := Gate.cnotApplication source control output different controlQubit targetQubit
  let ambientGate := Gate.cnotApplication target (placement.position control)
    (placement.position output) (fun equal => different (placement.position.injective equal))
    ((congrArg QuantumWire.dimension (placement.wire_eq control)).trans controlQubit)
    ((congrArg QuantumWire.dimension (placement.wire_eq output)).trans targetQubit)
  change placement.liftOperator localGate.operator = ambientGate.operator
  have same : localGate.occurrence = ambientGate.occurrence := by
    change GateModel.Occurrence.mk (model := AlgorithmGate.model) AlgorithmGate.Token.cnot
      localGate.occurrence.placement =
        GateModel.Occurrence.mk AlgorithmGate.Token.cnot ambientGate.occurrence.placement
    apply congrArg (GateModel.Occurrence.mk (model := AlgorithmGate.model) AlgorithmGate.Token.cnot)
    apply same_signature_placement
    apply same_layout
    funext index
    change Fin 2 at index
    fin_cases index
    · exact (placement.wire_eq control).symm
    · exact (placement.wire_eq output).symm
  apply lift_occurrence placement localGate ambientGate same
  intro index
  change Fin 2 at index
  fin_cases index <;> rfl

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
