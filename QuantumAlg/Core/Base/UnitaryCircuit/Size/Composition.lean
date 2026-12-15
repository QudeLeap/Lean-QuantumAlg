/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.UnitaryCircuit.Size
public import QuantumAlg.Core.Base.UnitaryCircuit.Placement
public import QuantumAlg.Core.Base.UnitaryCircuit.Binary.Prefix
public import QuantumAlg.Core.Base.UnitaryCircuit.Binary.Suffix
public import QuantumAlg.Core.Base.Layout.Quantum.Append.Embedding
import all QuantumAlg.Core.Base.UnitaryCircuit.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Physical
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Prefix
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Suffix
import all QuantumAlg.Core.Base.Layout.Quantum.Append.Embedding
import Lean.Elab.Tactic.Omega

/-!
# Exact stored syntax size through composition and physical placement

These equations use the single size projection of the complete unitary tree.
Relabeling preserves every node. Physical embedding adds one node, including
empty complements. A list fold stores one sequential node per listed child.
Zero repetitions still store their body; indexed products store their start
and every indexed child, independently of the number of executed events.
-/

namespace QuantumAlg.UnitarySequence

variable {gates : GateModel} {oracles : OracleModel}
  {count : Nat} {layout : QuantumLayout count}

/-- Physical address relocation preserves every constructor and stored subtree. -/
lemma unitarySequence_relabel_size (physical : Nat ↪ Nat)
    (sequence : UnitarySequence gates oracles layout) :
    (relabel physical sequence).size = sequence.size := by
  induction sequence with
  | id => rfl
  | leaf => rfl
  | seq left right leftIH rightIH => simp only [relabel, size, leftIH, rightIH]
  | embed placement body bodyIH => simp only [relabel, size, bodyIH]
  | parallel left right leftPlacement rightPlacement disjoint leftIH rightIH =>
      simp only [relabel, size, leftIH, rightIH]
  | iterate repetitions body bodyIH => simp only [relabel, size, bodyIH]
  | indexedProduct label steps start step startIH stepIH =>
      simp only [relabel, size, startIH, stepIH]
  | macroCall name body bodyIH => simp only [relabel, size, bodyIH]

end QuantumAlg.UnitarySequence

namespace QuantumAlg.UnitaryCircuit

open scoped BigOperators

noncomputable section

variable {gates : GateModel} {oracles : OracleModel}
  {count : Nat} {layout : QuantumLayout count}

/-- An identity is one stored node even though it emits no events. -/
lemma unitaryCircuit_identity_size (gates : GateModel) (oracles : OracleModel)
    {count : Nat} (layout : QuantumLayout count) :
    (identity gates oracles layout).size = 1 := rfl

/-- An actual native or query application occupies one leaf. -/
lemma unitaryCircuit_ofLeaf_size (leaf : UnitaryLeaf gates oracles layout) :
    (ofLeaf leaf).size = 1 := rfl

/-- Sequential syntax retains both complete children and their composition node. -/
lemma unitaryCircuit_seq_size (left right : UnitaryCircuit gates oracles layout) :
    (left.seq right).size = 1 + left.size + right.size := rfl

/-- Physical embedding stores its complete original body beneath one node. -/
lemma unitaryCircuit_embed_size {small large : Nat}
    {source : QuantumLayout small} {target : QuantumLayout large}
    (placement : QuantumLayout.Embedding source target)
    (body : UnitaryCircuit gates oracles source) :
    (body.embed placement).size = 1 + body.size := rfl

/-- Both actual disjoint branches contribute, regardless of their execution depth. -/
lemma unitaryCircuit_parallel_size {leftCount rightCount count : Nat}
    {leftLayout : QuantumLayout leftCount} {rightLayout : QuantumLayout rightCount}
    {layout : QuantumLayout count}
    (left : UnitaryCircuit gates oracles leftLayout)
    (right : UnitaryCircuit gates oracles rightLayout)
    (leftPlacement : QuantumLayout.Embedding leftLayout layout)
    (rightPlacement : QuantumLayout.Embedding rightLayout layout)
    (disjoint : Disjoint leftPlacement.selection rightPlacement.selection) :
    (parallel left right leftPlacement rightPlacement disjoint).size =
      1 + left.size + right.size := rfl

/-- The stored body is counted once, including when the execution repeats zero times. -/
lemma unitaryCircuit_iterate_size (repetitions : Nat)
    (body : UnitaryCircuit gates oracles layout) :
    (iterate repetitions body).size = 1 + body.size := rfl

/-- The complete indexed family contributes; an empty family still retains its start. -/
lemma unitaryCircuit_indexedProduct_size (label : String) (steps : Nat)
    (start : UnitaryCircuit gates oracles layout)
    (step : Fin steps → UnitaryCircuit gates oracles layout) :
    (indexedProduct label steps start step).size =
      1 + start.size + ∑ index, (step index).size := rfl

/-- A macro node counts its actual implementation in full. -/
lemma unitaryCircuit_macroCall_size (name : String)
    (body : UnitaryCircuit gates oracles layout) :
    (macroCall name body).size = 1 + body.size := rfl

/-- A sequential list fold retains its start, all children, and one node per step. -/
lemma unitaryCircuit_sequenceList_size (start : UnitaryCircuit gates oracles layout)
    (steps : List (UnitaryCircuit gates oracles layout)) :
    (sequenceList start steps).size =
      start.size + (steps.map fun step => step.size).sum + steps.length := by
  induction steps generalizing start with
  | nil =>
      simp only [sequenceList, List.foldl_nil, List.map_nil, List.sum_nil, List.length_nil,
        Nat.add_zero]
  | cons step rest induction =>
      change (sequenceList (start.seq step) rest).size = _
      rw [induction, unitaryCircuit_seq_size]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- Circuit relocation changes physical addresses without changing stored syntax size. -/
lemma unitaryCircuit_relabel_size (body : UnitaryCircuit gates oracles layout)
    (physical : Nat ↪ Nat) : (body.relabel physical).size = body.size :=
  UnitarySequence.unitarySequence_relabel_size physical body.sequence

/-- Relocation followed by the actual physical placement adds precisely its embedding node. -/
lemma unitaryCircuit_placeAt_size {small large : Nat}
    (source : QuantumLayout small) (target : QuantumLayout large)
    (position : Fin small ↪ Fin large)
    (dimensions : ∀ index,
      (source.wire index).dimension = (target.wire (position index)).dimension)
    (body : UnitaryCircuit gates oracles source) :
    (placeAt source target position dimensions body).size = 1 + body.size := by
  simp only [placeAt, unitaryCircuit_embed_size, unitaryCircuit_relabel_size]

/-- An actual left segment in an appended layout adds only one embedding node. -/
lemma unitaryCircuit_appendLeft_size {leftCount rightCount : Nat}
    (leftLayout : QuantumLayout leftCount) (rightLayout : QuantumLayout rightCount)
    (disjoint : List.Disjoint leftLayout.identities rightLayout.identities)
    (body : UnitaryCircuit gates oracles leftLayout) :
    (body.embed (QuantumLayout.appendLeftEmbedding leftLayout rightLayout disjoint)).size =
      1 + body.size := rfl

/-- An actual right segment in an appended layout adds only one embedding node. -/
lemma unitaryCircuit_appendRight_size {leftCount rightCount : Nat}
    (leftLayout : QuantumLayout leftCount) (rightLayout : QuantumLayout rightCount)
    (disjoint : List.Disjoint leftLayout.identities rightLayout.identities)
    (body : UnitaryCircuit gates oracles rightLayout) :
    (body.embed (QuantumLayout.appendRightEmbedding leftLayout rightLayout disjoint)).size =
      1 + body.size := rfl

/-- Canonical prefix placement stores one embedding even when the suffix width is zero. -/
lemma unitaryCircuit_onBinaryPrefix_size {prefixWidth : Nat} (suffixWidth : Nat)
    (body : UnitaryCircuit gates oracles
      (QuantumSignature.qubits prefixWidth).canonicalPlacement.layout) :
    (onBinaryPrefix suffixWidth body).size = 1 + body.size := rfl

/-- Canonical suffix placement retains every node through relocation and adds one embedding. -/
lemma unitaryCircuit_onBinarySuffix_size {suffixWidth : Nat} (prefixWidth : Nat)
    (body : UnitaryCircuit gates oracles
      (QuantumSignature.qubits suffixWidth).canonicalPlacement.layout) :
    (onBinarySuffix prefixWidth body).size = 1 + body.size := by
  change 1 + (body.relabel (binarySuffixShift prefixWidth)).size = 1 + body.size
  rw [unitaryCircuit_relabel_size]

/-- The typed-qubit suffix wrapper retains that same exact stored tree. -/
lemma unitaryCircuit_onCanonicalBinarySuffix_size {suffixWidth : Nat} (prefixWidth : Nat)
    (body : UnitaryCircuit gates oracles (QubitLayout.canonical suffixWidth).toQuantum) :
    (onCanonicalBinarySuffix prefixWidth body).size = 1 + body.size :=
  unitaryCircuit_onBinarySuffix_size prefixWidth body

end

end QuantumAlg.UnitaryCircuit
