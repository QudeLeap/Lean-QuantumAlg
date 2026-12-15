/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Owned.ClassicalInputs
import all QuantumAlg.Core.Execution.Owned.ClassicalInputs

/-! # Writable original classical cells beneath a newly prepared quantum layout -/

namespace QuantumAlg.CWriteRef

/-- Preserve the original writable role and slot while adding a disjoint owned quantum layout. -/
public def underOwnedLayout {ctx : RuntimeCtx .quantum} {shape : CShape}
    (ref : CWriteRef ctx shape) (key : StorageKey) {count : Nat}
    (layout : QuantumLayout count) (fresh : key ∉ ctx.keys)
    (disjoint : List.Disjoint layout.identities ctx.physicalIdx) :
    CWriteRef (ctx.addOwnedLayout key layout fresh disjoint) shape where
  toCStorageRef := ref.toCStorageRef.underOwnedLayout key layout fresh disjoint
  writable := ref.writable

private lemma underOwnedLayout_key_proof {ctx : RuntimeCtx .quantum} {shape : CShape}
    (ref : CWriteRef ctx shape) (key : StorageKey) {count : Nat}
    (layout : QuantumLayout count) (fresh : key ∉ ctx.keys)
    (disjoint : List.Disjoint layout.identities ctx.physicalIdx) :
    (ref.underOwnedLayout key layout fresh disjoint).key = ref.key := rfl

/-- Quantum allocation keeps the exact original classical storage identity. -/
public lemma writeRef_underOwnedLayout_key {ctx : RuntimeCtx .quantum} {shape : CShape}
    (ref : CWriteRef ctx shape) (key : StorageKey) {count : Nat}
    (layout : QuantumLayout count) (fresh : key ∉ ctx.keys)
    (disjoint : List.Disjoint layout.identities ctx.physicalIdx) :
    (ref.underOwnedLayout key layout fresh disjoint).key = ref.key :=
  underOwnedLayout_key_proof ref key layout fresh disjoint

end QuantumAlg.CWriteRef
