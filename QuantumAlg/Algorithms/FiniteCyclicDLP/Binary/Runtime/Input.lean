/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Geometry
public import QuantumAlg.Core.Execution.Circuit
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Geometry
import all QuantumAlg.Core.Execution.Circuit
import all QuantumAlg.Core.Execution.Owned.ClassicalInputs

/-! # Borrow the three specified inputs and allocate the original physical bank once -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

private abbrev empty : RuntimeCtx .quantum := RuntimeCtx.empty

private abbrev groupShape : CShape := .finite (ClassicalFiniteGroupOracle.cardinality G)

private def orderContext : RuntimeCtx .quantum :=
  empty.addBorrowedInput ⟨0⟩ (.unsignedWord (geometry.orderWidth + 1)) (by decide)

private lemma generatorFresh : (⟨1⟩ : StorageKey) ∉ (orderContext geometry).keys := by
  change (⟨1⟩ : StorageKey) ∉ [⟨0⟩]
  decide

private def generatorContext : RuntimeCtx .quantum :=
  (orderContext geometry).addBorrowedInput ⟨1⟩ (groupShape G) (generatorFresh geometry)

private lemma targetFresh : (⟨2⟩ : StorageKey) ∉ (generatorContext geometry G).keys := by
  change (⟨2⟩ : StorageKey) ∉ [⟨1⟩, ⟨0⟩]
  decide

/-- The caller context with distinct borrowed order, generator, and target cells. -/
public def inputContext : RuntimeCtx .quantum :=
  (generatorContext geometry G).addBorrowedInput ⟨2⟩ (groupShape G) (targetFresh geometry G)

/-- The caller supplies three distinct borrowed cells in the ordinary execution context. -/
def inputRefs : Inputs geometry G (inputContext geometry G) where
  order :=
    ((CInputRef.storage (CStorageRef.borrowedInputHead empty ⟨0⟩
      (.unsignedWord (geometry.orderWidth + 1)) (by decide))).underBorrowedInput
      ⟨1⟩ (groupShape G) (generatorFresh geometry)).underBorrowedInput
        ⟨2⟩ (groupShape G) (targetFresh geometry G)
  generator :=
    (CInputRef.storage (CStorageRef.borrowedInputHead (orderContext geometry) ⟨1⟩
      (groupShape G) (generatorFresh geometry))).underBorrowedInput
        ⟨2⟩ (groupShape G) (targetFresh geometry G)
  target :=
    .storage (CStorageRef.borrowedInputHead (generatorContext geometry G) ⟨2⟩
      (groupShape G) (targetFresh geometry G))

private lemma bankFresh : (⟨3⟩ : StorageKey) ∉ (inputContext geometry G).keys := by
  change (⟨3⟩ : StorageKey) ∉ [⟨2⟩, ⟨1⟩, ⟨0⟩]
  decide

private lemma bankDisjoint :
    List.Disjoint geometry.layout.identities (inputContext geometry G).physicalIdx := by
  change List.Disjoint geometry.layout.identities []
  exact List.disjoint_nil_right _

/-- The original three borrowed inputs remain live below the one zero-initialized bank. -/
def bankContext : RuntimeCtx .quantum :=
  (inputContext geometry G).addOwnedLayout ⟨3⟩ geometry.layout (bankFresh geometry G)
    (bankDisjoint geometry G)

/-- A single physical allocation uses exactly the original wire order and dimensions. -/
def prepareBank : Circuit (geometry.model G) (inputContext geometry G) (bankContext geometry G) :=
  .prepareZero (inputContext geometry G) ⟨3⟩ geometry.layout (bankFresh geometry G)
    (bankDisjoint geometry G)

def bankInputs : Inputs geometry G (bankContext geometry G) :=
  let refs := inputRefs geometry G
  let fresh := bankFresh geometry G
  let disjoint := bankDisjoint geometry G
  ⟨refs.order.underOwnedLayout ⟨3⟩ geometry.layout fresh disjoint,
    refs.generator.underOwnedLayout ⟨3⟩ geometry.layout fresh disjoint,
    refs.target.underOwnedLayout ⟨3⟩ geometry.layout fresh disjoint⟩

lemma bankWires : geometry.layout.wires = (bankContext geometry G).quantumLayout.wires := by
  rw [RuntimeCtx.quantumLayout_wires]
  change geometry.layout.wires = geometry.layout.wires ++ []
  exact (List.append_nil _).symm

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
