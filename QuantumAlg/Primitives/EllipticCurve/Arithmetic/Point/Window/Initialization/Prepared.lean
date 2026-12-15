/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Stored.Support
import all QuantumAlg.Core.Execution.Preparation.Seed
import all QuantumAlg.Core.Execution.Prepared.LayoutAgreement
import all QuantumAlg.Core.Execution.Owned.ClassicalInputs

/-!
# Actual zero allocation followed by the paid stored-coordinate load

The original empty quantum context admits the complete physical bank once.
The same allocated entry supplies the coordinate targets, and both classical
sources are transported beneath that entry. Complete output blocks are
supported on the affine blank read from their own actual Store. This is the
initial allocation; subsequent reuse must obtain zero support from its real
cleanup instead of allocating another bank.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Initialization

namespace Prepared

open Execution
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable (base : RuntimeCtx .quantum) (capacity : Nat)
  (physical : QubitLayout (encoding capacity).width) (key : StorageKey)
  (fresh : key ∉ base.keys)
  (disjoint : List.Disjoint
    physical.toQuantum.identities base.physicalIdx)

/-- The initial allocation uses the supplied complete physical layout exactly once. -/
def prepare (services : ClassicalOracleModel) :
    Circuit (.quantum AlgorithmGate.model .empty BitWord.model services) base
      (RuntimeCtx.addOwnedLayout base key physical.toQuantum fresh disjoint) :=
  .prepareZero base key physical.toQuantum fresh disjoint

/-- The same owned entry introduced by the actual zero-preparation instruction. -/
def bank :
    OwnedBank (RuntimeCtx.addOwnedLayout base key physical.toQuantum fresh disjoint) :=
  OwnedBank.prepared base key physical.toQuantum fresh disjoint

/-- Original full coordinate wires inside that exact allocated entry. -/
def positions :
    Fin (capacity + capacity) ↪ Fin (bank base capacity physical key fresh disjoint).count :=
  ⟨fun index => ((word capacity).bit index).wire, word_distinct capacity⟩

lemma placement (index : Fin (capacity + capacity)) :
    physical.toQuantum.wire ((word capacity).bit index).wire =
      (bank base capacity physical key fresh disjoint).layout.wire
        (positions base capacity physical key fresh disjoint index) := rfl

/-- Every original structural operand retains its real source under the new owned entry. -/
def input (source : CInputRef base (.unsignedWord capacity)) :
    CInputRef (RuntimeCtx.addOwnedLayout base key physical.toQuantum fresh disjoint)
      (.unsignedWord capacity) :=
  source.underOwnedLayout key physical.toQuantum fresh disjoint

lemma sameWires (empty : base.quantumWires = []) :
    physical.toQuantum.wires =
      (RuntimeCtx.addOwnedLayout base key physical.toQuantum fresh
        disjoint).quantumLayout.wires := by
  rw [RuntimeCtx.quantumLayout_wires, RuntimeCtx.runtimeCtx_quantumWires_addOwnedLayout,
    empty, List.append_nil]

lemma zero_supported (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History)) :
    BasisSeeded.Holds
      (Stored.basis physical (sameWires base capacity physical key fresh disjoint empty)
        (zeroRaw capacity))
      ((Circuit.prepareZero (gates := AlgorithmGate.model) (oracles := .empty)
        (operations := BitWord.model) (classicalOracles := services)
        base key physical.toQuantum fresh disjoint).execute environment Reference state) := by
  have noSystems : base.systemCount = 0 := by
    change base.quantumWires.length = 0
    rw [empty]
    rfl
  have actual := Circuit.prepareZero_empty_seeded key physical.toQuantum fresh disjoint
    noSystems environment state
  have label : preparedEmptyBasisEquiv base key physical.toQuantum fresh disjoint noSystems
      (BasisPreparation.zero physical.toQuantum).value =
        Stored.basis physical (sameWires base capacity physical key fresh disjoint empty)
          (zeroRaw capacity) := by
    rw [preparedEmptyBasisEquiv_eq_basisOfEqualWires base key physical.toQuantum fresh
      disjoint noSystems (sameWires base capacity physical key fresh disjoint empty)]
    exact congrArg (basisOfEqualWires physical.toQuantum
      (RuntimeCtx.addOwnedLayout base key physical.toQuantum fresh disjoint).quantumLayout
      (sameWires base capacity physical key fresh disjoint empty))
        (zeroRaw_basis_at capacity physical).symm
  exact label ▸ actual

/-- A single actual allocation and the paid parallel load, with both real source operands. -/
def code (x y : CInputRef base (.unsignedWord capacity)) (services : ClassicalOracleModel) :
    Circuit (.quantum AlgorithmGate.model .empty BitWord.model services) base
      (RuntimeCtx.addOwnedLayout base key physical.toQuantum fresh disjoint) :=
  (prepare base capacity physical key fresh disjoint services).seq
    (Stored.code (bank base capacity physical key fresh disjoint) physical
      (positions base capacity physical key fresh disjoint)
      (placement base capacity physical key fresh disjoint)
      (input base capacity physical key fresh disjoint x)
      (input base capacity physical key fresh disjoint y) services)

/-- Canonical placement retains the original allocation and paid-load instruction tree. -/
lemma code_canonical (x y : CInputRef base (.unsignedWord capacity))
    (services : ClassicalOracleModel)
    (fresh : key ∉ base.keys)
    (disjoint : List.Disjoint
      (QubitLayout.canonical (encoding capacity).width).toQuantum.identities base.physicalIdx) :
    code base capacity (QubitLayout.canonical _) key fresh disjoint x y services =
      (Circuit.prepareZero base key
        (QubitLayout.canonical (encoding capacity).width).toQuantum fresh disjoint).seq
        (Stored.code (bank base capacity (QubitLayout.canonical _) key fresh disjoint)
          (QubitLayout.canonical _) (positions base capacity (QubitLayout.canonical _)
            key fresh disjoint)
          (placement base capacity (QubitLayout.canonical _) key fresh disjoint)
          (input base capacity (QubitLayout.canonical _) key fresh disjoint x)
          (input base capacity (QubitLayout.canonical _) key fresh disjoint y) services) := rfl

/-- The actual prepare/load sequence establishes the complete stored blank on every output path. -/
lemma code_loaded_diagonal (empty : base.quantumWires = [])
    (x y : CInputRef base (.unsignedWord capacity)) (services : ClassicalOracleModel)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (result : Store (RuntimeCtx.addOwnedLayout base key physical.toQuantum fresh disjoint) ×
      (services.HiddenState ×
        (History × (code base capacity physical key fresh disjoint x y services).Path)))
    (row : (RuntimeCtx.addOwnedLayout base key physical.toQuantum fresh disjoint).register.Index)
    (reference : Reference.Index)
    (outside : row ≠ Stored.loadedBasis physical
      (sameWires base capacity physical key fresh disjoint empty)
      (input base capacity physical key fresh disjoint x)
      (input base capacity physical key fresh disjoint y)
      result.1) :
    (((code base capacity physical key fresh disjoint x y services).execute
      environment Reference state).block result).matrix (row, reference) (row, reference) = 0 := by
  let first := Circuit.prepareZero (gates := AlgorithmGate.model) (oracles := .empty)
    (operations := BitWord.model) (classicalOracles := services)
    base key physical.toQuantum fresh disjoint
  let loaded := Stored.code (bank base capacity physical key fresh disjoint) physical
    (positions base capacity physical key fresh disjoint)
      (placement base capacity physical key fresh disjoint)
    (input base capacity physical key fresh disjoint x)
      (input base capacity physical key fresh disjoint y) services
  change Store (RuntimeCtx.addOwnedLayout base key physical.toQuantum fresh disjoint) ×
    (services.HiddenState × (History × (first.Path × loaded.Path))) at result
  change ((((first.seq loaded).execute environment Reference state).block result).matrix
    (row, reference) (row, reference)) = 0
  let update :
      Store (RuntimeCtx.addOwnedLayout base key physical.toQuantum fresh disjoint) ×
        (services.HiddenState × ((History × first.Path) × loaded.Path)) →
      Store (RuntimeCtx.addOwnedLayout base key physical.toQuantum fresh disjoint) ×
        (services.HiddenState × (History × (first.Path × loaded.Path))) := fun entry =>
    (entry.1, (entry.2.1, (entry.2.2.1.1, (entry.2.2.1.2, entry.2.2.2))))
  have mapped : (first.seq loaded).execute environment Reference state =
      @ExecutionState.mapClassical _ _ _ _ _ (Classical.decEq _)
        (loaded.execute environment Reference (first.execute environment Reference state))
        update :=
    (Circuit.execute_seq (environment := environment) first loaded state).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  rw [mapped, @ExecutionState.mapClassical_block_matrix _ _ _ _ (Classical.decEq _) _
    _ update result, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro entry _
  by_cases selected :
      (entry.1, (entry.2.1, (entry.2.2.1.1, (entry.2.2.1.2, entry.2.2.2)))) = result
  · simp only [update, ite_eq_left selected]
    have sameStore : entry.1 = result.1 := congrArg Prod.fst selected
    exact Stored.code_loaded_diagonal physical
      (sameWires base capacity physical key fresh disjoint empty)
      (bank base capacity physical key fresh disjoint)
      (positions base capacity physical key fresh disjoint)
      (placement base capacity physical key fresh disjoint)
      (input base capacity physical key fresh disjoint x)
      (input base capacity physical key fresh disjoint y) services environment Reference
      (first.execute environment Reference state)
      (zero_supported base capacity physical key fresh disjoint empty services environment
        Reference state)
      entry row reference (by simpa only [sameStore] using outside)
  · simp only [update, ite_eq_right selected, Matrix.zero_apply]

end

end Prepared

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Initialization
