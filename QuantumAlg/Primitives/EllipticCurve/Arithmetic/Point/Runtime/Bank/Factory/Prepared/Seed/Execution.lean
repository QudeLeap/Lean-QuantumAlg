/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Pushforward.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Seed.Columns
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Scope.Hybrid

/-!
# Actual seed records and full support before the first modulus-scoped body

Resident seeding consumes the complete output of the same coordinate loader.
Every original Store, service label, chronological path and Reference is
retained. Full-label support uses the actual returned modulus and coordinates;
the arithmetic condition on the modulus is separate from the derived N flag.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Seed

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open scoped BigOperators

local instance {A : Type} : DecidableEq A := Classical.decEq A

/-- Abstract full-record transport keeps every fiber and external reference index. -/
private lemma unitary_record_diagonal {C D : Type} [Fintype C] [Fintype D]
    {decision : DecidableEq D} {R Reference : Register}
    (state : ExecutionState C (R.prod Reference)) (operator : C → UnitaryOperator R)
    (record : C → D) (returned : D) (source : C → R.Index) (target row : R.Index)
    (reference : Reference.Index)
    (supported : ∀ entry, record entry = returned → ∀ value, value ≠ source entry →
      (state.block entry).matrix (value, reference) (value, reference) = 0)
    (columns : ∀ entry, record entry = returned →
      (operator entry).applyVec (NormalizedVector.ket (source entry)).vec =
        (NormalizedVector.ket target).vec)
    (outside : row ≠ target) :
    ((@ExecutionState.mapClassical C D _ _ _ decision
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (operator entry) (1 : UnitaryOperator Reference)) record).block returned).matrix
          (row, reference) (row, reference) = 0 := by
  rw [ExecutionState.mapClassical_block_matrix, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro original _
  by_cases selected : record original = returned
  · simp only [ite_eq_left selected, ExecutionState.applyUnitary_block]
    apply Window.Initialization.Fields.unitary_image_diagonal_zero (state.block original)
      (operator original) (fun value => value = source original) row reference
    · exact supported original selected
    · intro value same
      subst value
      have entry := congrArg (fun vector => vector row) (columns original selected)
      simpa only [UnitaryOperator.applyVec, HilbertOperator.applyVec_ket,
        NormalizedVector.ket_apply, ite_eq_right outside] using entry
  · simp only [ite_eq_right selected, Matrix.zero_apply]

/-- Mathematical form of a fiber-indexed unitary followed by its complete record map. -/
private def recordedState {C D : Type} [Fintype C] [Fintype D]
    {decision : DecidableEq D} {R Reference : Register}
    (state : ExecutionState C (R.prod Reference)) (operator : C → UnitaryOperator R)
    (record : C → D) : ExecutionState D (R.prod Reference) :=
  @ExecutionState.mapClassical C D _ _ _ decision
    (state.applyUnitary fun entry => UnitaryOperator.prodTensor
      (operator entry) (1 : UnitaryOperator Reference)) record

/-- Complete-label functions transport support without imposing any record injectivity. -/
private lemma recorded_state_diagonal {C D : Type} [Fintype C] [Fintype D]
    {decision : DecidableEq D} {R Reference : Register}
    (state : ExecutionState C (R.prod Reference))
    (result : ExecutionState D (R.prod Reference))
    (operator : C → UnitaryOperator R) (record : C → D)
    (execution : result =
      @recordedState C D _ _ decision R Reference state operator record)
    (domain : D → Prop) (source : C → R.Index) (target : D → R.Index)
    (columns : ∀ original, domain (record original) →
      (operator original).applyVec (NormalizedVector.ket (R := R) (source original)).vec =
        (NormalizedVector.ket (R := R) (target (record original))).vec)
    (supported : ∀ original row reference, domain (record original) →
      row ≠ source original → (state.block original).matrix
        (row, reference) (row, reference) = 0) :
    ∀ returned row reference, domain returned → row ≠ target returned →
      (result.block returned).matrix (row, reference) (row, reference) = 0 := by
  intro returned row reference inside outside
  have actual := congrArg
    (fun output : ExecutionState D (R.prod Reference) =>
      (output.block returned).matrix (row, reference) (row, reference)) execution
  refine actual.trans (@unitary_record_diagonal C D _ _ decision R Reference
    state operator record returned source (target returned) row reference ?_ ?_ outside)
  · intro original selected value absent
    exact supported original value reference ((congrArg domain selected).mpr inside) absent
  · intro original selected
    exact (columns original ((congrArg domain selected).mpr inside)).trans
      (congrArg (fun value => (NormalizedVector.ket (R := R) (target value)).vec) selected)

/-- Chronological reassociation transports a Store-dependent support predicate unchanged. -/
private lemma history_diagonal {ctx : RuntimeCtx .quantum} {Reference : Register}
    {H K : Type} [Fintype H] [Fintype K] (state : State ctx Reference H)
    (historyMap : H → K) (domain : Store ctx → Prop)
    (source : Store ctx → ctx.register.Index)
    (supported : ∀ entry row reference, domain entry.1 → row ≠ source entry.1 →
      (state.block entry).matrix (row, reference) (row, reference) = 0) :
    ∀ returned row reference, domain returned.1 → row ≠ source returned.1 →
      ((state.mapHistory historyMap).block returned).matrix
        (row, reference) (row, reference) = 0 := by
  intro returned row reference inside outside
  by_contra present
  obtain ⟨original, selected, contributing⟩ :=
    ExecutionState.mapClassical_matrix_entry_ne_zero_source state
      (fun value => (value.1, historyMap value.2)) returned
      (row, reference) (row, reference) present
  have same : original.1 = returned.1 := congrArg Prod.fst selected
  exact contributing (supported original row reference
    ((congrArg domain same).mpr inside) (fun eq => outside (eq.trans (congrArg source same))))

/-- Sequence support is proved with abstract paths before either actual program is substituted. -/
private lemma sequence_diagonal {services : ClassicalOracleModel}
    {base ctx : RuntimeCtx .quantum}
    (first : Circuit (StoredWordInput.model services) base ctx)
    (second : Circuit (StoredWordInput.model services) ctx ctx)
    (environment : (StoredWordInput.model services).Environment)
    (domain : Store ctx → Prop) (source target : Store ctx → ctx.register.Index)
    (second_support : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      (∀ original row reference, row ≠ source original.1 →
        (state.block original).matrix (row, reference) (row, reference) = 0) →
      ∀ returned row reference, domain returned.1 → row ≠ target returned.1 →
        ((second.execute environment Reference state).block returned).matrix
          (row, reference) (row, reference) = 0)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (first_support : ∀ original row reference, row ≠ source original.1 →
      ((first.execute environment Reference state).block original).matrix
        (row, reference) (row, reference) = 0) :
    ∀ returned row reference, domain returned.1 → row ≠ target returned.1 →
      (((first.seq second).execute environment Reference state).block returned).matrix
        (row, reference) (row, reference) = 0 := by
  rw [Circuit.execute_seq]
  exact history_diagonal _ _ domain target
    (second_support Reference (first.execute environment Reference state) first_support)

/-- Entering the actual fresh lexical cell preserves all complete quantum support. -/
private lemma workspace_diagonal {ctx : RuntimeCtx .quantum} {Reference : Register}
    {H : Type} [Fintype H] (state : State ctx Reference H)
    (key : StorageKey) (fresh : key ∉ ctx.keys)
    (domain : Store ctx → Prop) (source : Store ctx → ctx.register.Index)
    (supported : ∀ entry row reference, domain entry.1 → row ≠ source entry.1 →
      (state.block entry).matrix (row, reference) (row, reference) = 0) :
    ∀ returned row reference, domain (Store.popWorkspace key .bit fresh returned.1) →
      row ≠ source (Store.popWorkspace key .bit fresh returned.1) →
      ((state.pushWorkspace key .bit fresh).block returned).matrix
        (row, reference) (row, reference) = 0 := by
  intro returned row reference inside outside
  by_contra present
  obtain ⟨original, selected, contributing⟩ :=
    ExecutionState.mapClassical_matrix_entry_ne_zero_source state
      (fun value => (value.1.pushWorkspace key .bit fresh, value.2)) returned
      (row, reference) (row, reference) present
  have same : original.1 = Store.popWorkspace key .bit fresh returned.1 :=
    (Store.popWorkspace_pushWorkspace original.1 key .bit fresh).symm.trans
      (congrArg (Store.popWorkspace key .bit fresh) (congrArg Prod.fst selected))
  exact contributing (supported original row reference
    ((congrArg domain same).mpr inside) (fun eq => outside (eq.trans (congrArg source same))))

/-- Typed paid-load record equation avoids reducing a caller's concrete path representation. -/
private lemma scoped_load_execute {Data : Type} {encoding : BinaryLabelEncoding Data}
    {n : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : EncodedBit.Word encoding n) (input : CInputRef ctx (.unsignedWord n))
    (key : StorageKey) (fresh : key ∉ ctx.keys)
    (environment : (StoredWordInput.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (StoredWordScope.workCtx key fresh) Reference (services.HiddenState × History)) :
    (StoredWordScope.load physical sameWires target input key fresh).execute
      environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (StoredWordScope.loadOperator physical sameWires target input key fresh
          entry.1 environment.quantum) (1 : UnitaryOperator Reference)).mapClassical
          (fun entry =>
            let saved := StoredWordScope.loadRecord physical sameWires target input key fresh
              entry.1
            (saved.1, (entry.2.1, (entry.2.2, saved.2)))) :=
  StoredWordInput.code_execute_original physical
    (StoredWordScope.scoped_wires physical sameWires key fresh) target
    (StoredWordScope.source input key fresh) (StoredWordScope.scratch key fresh)
    (StoredWordScope.source_separate input key fresh) environment Reference state

variable (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
  (empty : base.quantumWires = []) (services : ClassicalOracleModel)
  (input : CInputRef base (Input.shape w capacity))

/-- The actual seed record restores the entire original Store and keeps its true copied-bit path. -/
lemma code_execute (environment : (StoredWordInput.model services).Environment) :
    ∃ path : Store (context base w capacity baseCount empty) →
        (code base w capacity baseCount empty services input).Path,
      ∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State (context base w capacity baseCount empty) Reference
          (services.HiddenState × History)),
        (code base w capacity baseCount empty services input).execute
          environment Reference state =
          (state.applyUnitary fun entry => UnitaryOperator.prodTensor
            (RuntimeSeed.storedOperator w (Load.windowBank base w capacity baseCount empty)
              (Initialization.windowLayout w) (window_wires base w capacity baseCount empty)
              (modulusRead base w capacity baseCount empty input) environment.quantum entry.1)
            (1 : UnitaryOperator Reference)).mapClassical fun entry =>
              (entry.1, (entry.2.1, (entry.2.2, path entry.1))) :=
  RuntimeSeed.code_execute w (Load.windowBank base w capacity baseCount empty)
    (Initialization.windowLayout w) (window_wires base w capacity baseCount empty)
    (modulusRead base w capacity baseCount empty input) environment

/-- The actual first paid loader's complete returned Store and path. -/
private def modulusLoadRecord (store : Store (scratchCtx base w capacity baseCount empty)) :
    Store (scratchCtx base w capacity baseCount empty) ×
      (load base w capacity baseCount empty services input).Path :=
  StoredWordScope.loadRecord (services := services)
    (QubitLayout.canonical (prefixEncoding w).width)
    (complete_wires base w capacity baseCount empty) (modulusWord w)
    (modulusRead base w capacity baseCount empty input)
    (scratchKey base w capacity baseCount empty)
    (context base w capacity baseCount empty).canonicalFreshKey_fresh store

/-- Mathematical matrix of the same paid loader, reading this original scratch-scope Store. -/
private def modulusLoadOperator (store : Store (scratchCtx base w capacity baseCount empty))
    (environment : OracleModel.empty.Interpretation) :
    UnitaryOperator (scratchCtx base w capacity baseCount empty).register :=
  StoredWordScope.loadOperator (QubitLayout.canonical (prefixEncoding w).width)
    (complete_wires base w capacity baseCount empty) (modulusWord w)
    (modulusRead base w capacity baseCount empty input)
    (scratchKey base w capacity baseCount empty)
    (context base w capacity baseCount empty).canonicalFreshKey_fresh store environment

/-- The first actual paid load has its whole real record and unchanged external Reference. -/
private lemma load_execute (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (scratchCtx base w capacity baseCount empty) Reference
      (services.HiddenState × History)) :
    (load base w capacity baseCount empty services input).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (modulusLoadOperator base w capacity baseCount empty input entry.1 environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let saved := modulusLoadRecord base w capacity baseCount empty services input entry.1
          (saved.1, (entry.2.1, (entry.2.2, saved.2)))) :=
  scoped_load_execute (Data := Prefix w) (encoding := prefixEncoding w) (n := w + 1)
    (ctx := context base w capacity baseCount empty) (services := services) (History := History)
    (QubitLayout.canonical (prefixEncoding w).width)
    (complete_wires base w capacity baseCount empty) (modulusWord w)
    (modulusRead base w capacity baseCount empty input)
    (scratchKey base w capacity baseCount empty)
    (context base w capacity baseCount empty).canonicalFreshKey_fresh environment Reference state

/-- The true load record preserves the modulus through preservation of its whole caller Store. -/
private lemma loadRecord_modulus (store : Store (scratchCtx base w capacity baseCount empty)) :
    modulus base w capacity baseCount empty input
      (callerStore base w capacity baseCount empty
        (StoredWordScope.loadRecord (services := services)
          (QubitLayout.canonical (prefixEncoding w).width)
          (complete_wires base w capacity baseCount empty) (modulusWord w)
          (modulusRead base w capacity baseCount empty input)
          (scratchKey base w capacity baseCount empty)
          (context base w capacity baseCount empty).canonicalFreshKey_fresh store).1) =
      modulus base w capacity baseCount empty input
        (callerStore base w capacity baseCount empty store) :=
  congrArg (modulus base w capacity baseCount empty input)
    (loadRecord_callerStore base w capacity baseCount empty input services store)

/-- The actual load's complete output label uses the identical preserved caller Store. -/
private lemma loadRecord_label (store : Store (scratchCtx base w capacity baseCount empty)) :
    entryLabel base w capacity baseCount empty input
      (StoredWordScope.loadRecord (services := services)
        (QubitLayout.canonical (prefixEncoding w).width)
        (complete_wires base w capacity baseCount empty) (modulusWord w)
        (modulusRead base w capacity baseCount empty input)
        (scratchKey base w capacity baseCount empty)
        (context base w capacity baseCount empty).canonicalFreshKey_fresh store).1 =
      entryLabel base w capacity baseCount empty input store := by
  unfold entryLabel
  rw [loadRecord_callerStore]

private lemma coordinates_diagonal (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (returned) (row : (context base w capacity baseCount empty).register.Index)
    (reference : Reference.Index)
    (outside : row ≠ basis base w capacity baseCount empty
      (Load.label base w capacity baseCount empty returned.1)) :
    (((Load.withCoordinates base w capacity baseCount empty services input).execute
      environment Reference state).block returned).matrix
        (row, reference) (row, reference) = 0 := by
  apply Load.withCoordinates_diagonal base w capacity baseCount empty services input
    environment Reference state returned row reference
  rintro ⟨saved, rfl, same⟩
  exact outside same

/-- The actual seed, applied to the actual loaded state, has its same-Store full-label support. -/
private lemma seeded_diagonal (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (context base w capacity baseCount empty) Reference
      (services.HiddenState × History))
    (supported : ∀ original value reference,
      value ≠ basis base w capacity baseCount empty
        (Load.label base w capacity baseCount empty original.1) →
      (state.block original).matrix (value, reference) (value, reference) = 0)
    (returned) (row : (context base w capacity baseCount empty).register.Index)
    (reference : Reference.Index)
    (nontrivial : 1 < modulus base w capacity baseCount empty input returned.1)
    (outside : row ≠ basis base w capacity baseCount empty
      (label base w capacity baseCount empty input returned.1)) :
    (((code base w capacity baseCount empty services input).execute environment Reference
      state).block returned).matrix
          (row, reference) (row, reference) = 0 := by
  obtain ⟨path, actual⟩ := code_execute base w capacity baseCount empty services input environment
  exact recorded_state_diagonal
    (C := Store (context base w capacity baseCount empty) × (services.HiddenState × History))
    (D := Store (context base w capacity baseCount empty) × (services.HiddenState ×
      (History × (code base w capacity baseCount empty services input).Path)))
    (R := (context base w capacity baseCount empty).register) (Reference := Reference) state
    ((code base w capacity baseCount empty services input).execute environment Reference state)
    (fun entry => RuntimeSeed.storedOperator w (Load.windowBank base w capacity baseCount empty)
      (Initialization.windowLayout w) (window_wires base w capacity baseCount empty)
      (modulusRead base w capacity baseCount empty input) environment.quantum entry.1)
    (fun entry => (entry.1, (entry.2.1, (entry.2.2, path entry.1))))
    (actual Reference (History := History) state)
    (fun entry => 1 < modulus base w capacity baseCount empty input entry.1)
    (fun entry => basis base w capacity baseCount empty
      (Load.label base w capacity baseCount empty entry.1))
    (fun entry => basis base w capacity baseCount empty
      (label base w capacity baseCount empty input entry.1))
    (fun entry inside => operator_column base w capacity baseCount empty input entry.1
      inside environment.quantum)
    (fun original value reference _inside absent => supported original value reference absent)
    returned row reference nontrivial outside

/-- The actual chronological preparation and seed retain full-label support under reassociation. -/
lemma withCoordinates_diagonal (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    : ∀ returned (row : (context base w capacity baseCount empty).register.Index)
      (reference : Reference.Index),
      1 < modulus base w capacity baseCount empty input returned.1 →
      row ≠ basis base w capacity baseCount empty
        (label base w capacity baseCount empty input returned.1) →
      (((withCoordinates base w capacity baseCount empty services input).execute
        environment Reference state).block returned).matrix
          (row, reference) (row, reference) = 0 := by
  exact sequence_diagonal (services := services) (base := base)
    (ctx := context base w capacity baseCount empty)
    (Load.withCoordinates base w capacity baseCount empty services input)
    (code base w capacity baseCount empty services input) environment
    (fun store => 1 < modulus base w capacity baseCount empty input store)
    (fun store => basis base w capacity baseCount empty
      (Load.label base w capacity baseCount empty store))
    (fun store => basis base w capacity baseCount empty
      (label base w capacity baseCount empty input store))
    (fun reference _ _ initial supported =>
      seeded_diagonal base w capacity baseCount empty services input environment reference
        initial supported)
    Reference state (coordinates_diagonal base w capacity baseCount empty services input
      environment Reference state)

/-- A supported diagonal fixes the whole physical label from this same returned Store. -/
lemma withCoordinates_supported_label (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (returned) (value : Prefix w) (reference : Reference.Index)
    (nontrivial : 1 < modulus base w capacity baseCount empty input returned.1)
    (nonzero : (((withCoordinates base w capacity baseCount empty services input).execute
      environment Reference state).block returned).matrix
        (basis base w capacity baseCount empty value, reference)
        (basis base w capacity baseCount empty value, reference) ≠ 0) :
    value = label base w capacity baseCount empty input returned.1 := by
  apply basis_injective base w capacity baseCount empty
  by_contra different
  exact nonzero (withCoordinates_diagonal base w capacity baseCount empty services input
    environment Reference state returned _ reference nontrivial different)

/-- The original N zero follows from the actual returned state, without a seed premise. -/
lemma withCoordinates_normal_zero (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (returned) (value : Prefix w) (reference : Reference.Index)
    (nontrivial : 1 < modulus base w capacity baseCount empty input returned.1)
    (nonzero : (((withCoordinates base w capacity baseCount empty services input).execute
      environment Reference state).block returned).matrix
        (basis base w capacity baseCount empty value, reference)
        (basis base w capacity baseCount empty value, reference) ≠ 0) :
    (Window.Control.normalBit (w + 1)).get value.2 = false := by
  rw [withCoordinates_supported_label base w capacity baseCount empty services input
    environment Reference state returned value reference nontrivial nonzero]
  exact label_normal base w capacity baseCount empty input returned.1

/-- Entering the actual lexical scratch and paid loader gives the state seen by the fixed body. -/
def entryState (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History)) :=
  (load base w capacity baseCount empty services input).execute environment Reference
    (((withCoordinates base w capacity baseCount empty services input).execute
      environment Reference state).pushWorkspace (scratchKey base w capacity baseCount empty)
        .bit (context base w capacity baseCount empty).canonicalFreshKey_fresh)

private lemma entered_diagonal (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (returned) (row : (scratchCtx base w capacity baseCount empty).register.Index)
    (reference : Reference.Index)
    (nontrivial : 1 < modulus base w capacity baseCount empty input
      (callerStore base w capacity baseCount empty returned.1))
    (outside : row ≠ basis base w capacity baseCount empty
      (label base w capacity baseCount empty input
        (callerStore base w capacity baseCount empty returned.1))) :
    ((((withCoordinates base w capacity baseCount empty services input).execute
      environment Reference state).pushWorkspace (scratchKey base w capacity baseCount empty)
        .bit (context base w capacity baseCount empty).canonicalFreshKey_fresh).block
          returned).matrix (row, reference) (row, reference) = 0 := by
  exact workspace_diagonal (ctx := context base w capacity baseCount empty)
    (Reference := Reference)
    (H := services.HiddenState ×
      (History × (withCoordinates base w capacity baseCount empty services input).Path))
    _ (scratchKey base w capacity baseCount empty)
    (context base w capacity baseCount empty).canonicalFreshKey_fresh
    (fun store => 1 < modulus base w capacity baseCount empty input store)
    (fun store => basis base w capacity baseCount empty
      (label base w capacity baseCount empty input store))
    (withCoordinates_diagonal base w capacity baseCount empty services input
      environment Reference state) returned row reference nontrivial outside

/-- The actual paid loader transports an already typed state's same-Store support. -/
private lemma loaded_diagonal (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (scratchCtx base w capacity baseCount empty) Reference
      (services.HiddenState × History))
    (supported : ∀ original value reference,
      1 < modulus base w capacity baseCount empty input
        (callerStore base w capacity baseCount empty original.1) →
      value ≠ basis base w capacity baseCount empty
        (label base w capacity baseCount empty input
          (callerStore base w capacity baseCount empty original.1)) →
      (state.block original).matrix (value, reference) (value, reference) = 0)
    (returned) (row : (scratchCtx base w capacity baseCount empty).register.Index)
    (reference : Reference.Index)
    (nontrivial : 1 < modulus base w capacity baseCount empty input
      (callerStore base w capacity baseCount empty returned.1))
    (outside : row ≠ basis base w capacity baseCount empty
      (entryLabel base w capacity baseCount empty input returned.1)) :
    (((load base w capacity baseCount empty services input).execute
      environment Reference state).block returned).matrix
        (row, reference) (row, reference) = 0 := by
  let record := modulusLoadRecord base w capacity baseCount empty services input
  let operator := fun store =>
    modulusLoadOperator base w capacity baseCount empty input store environment.quantum
  have actual := load_execute base w capacity baseCount empty services input
    environment Reference (History := History) state
  refine recorded_state_diagonal
    (C := Store (scratchCtx base w capacity baseCount empty) × (services.HiddenState × History))
    (D := Store (scratchCtx base w capacity baseCount empty) × (services.HiddenState ×
      (History × (load base w capacity baseCount empty services input).Path)))
    (R := (scratchCtx base w capacity baseCount empty).register) (Reference := Reference) state
    ((load base w capacity baseCount empty services input).execute environment Reference state)
    (fun entry => operator entry.1)
    (fun entry => ((record entry.1).1, (entry.2.1, (entry.2.2, (record entry.1).2)))) actual
    (fun entry => 1 < modulus base w capacity baseCount empty input
      (callerStore base w capacity baseCount empty entry.1))
    (fun entry => basis base w capacity baseCount empty
      (label base w capacity baseCount empty input
        (callerStore base w capacity baseCount empty entry.1)))
    (fun entry => basis base w capacity baseCount empty
      (entryLabel base w capacity baseCount empty input entry.1)) ?_ ?_
    returned row reference nontrivial outside
  · intro original _inside
    exact (loadOperator_column base w capacity baseCount empty input original.1
      environment.quantum).trans
        (congrArg (fun value => (NormalizedVector.ket
          (R := (scratchCtx base w capacity baseCount empty).register)
          (basis base w capacity baseCount empty value)).vec)
          (loadRecord_label base w capacity baseCount empty services input original.1).symm)
  · intro original value reference inside absent
    have read := loadRecord_modulus base w capacity baseCount empty services input original.1
    exact supported original value reference (Nat.lt_of_lt_of_eq inside read) absent

/-- The real first paid load establishes the complete entry label in its actual returned Store. -/
lemma entryState_diagonal (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (returned) (row : (scratchCtx base w capacity baseCount empty).register.Index)
    (reference : Reference.Index)
    (nontrivial : 1 < modulus base w capacity baseCount empty input
      (callerStore base w capacity baseCount empty returned.1))
    (outside : row ≠ basis base w capacity baseCount empty
      (entryLabel base w capacity baseCount empty input returned.1)) :
    ((entryState base w capacity baseCount empty services input environment Reference state).block
      returned).matrix (row, reference) (row, reference) = 0 :=
  loaded_diagonal base w capacity baseCount empty services input environment Reference
    (((withCoordinates base w capacity baseCount empty services input).execute
      environment Reference state).pushWorkspace (scratchKey base w capacity baseCount empty)
        .bit (context base w capacity baseCount empty).canonicalFreshKey_fresh)
    (entered_diagonal base w capacity baseCount empty services input
      environment Reference state) returned row reference nontrivial outside

/-- A supported diagonal fixes the whole physical label from this same returned Store. -/
lemma entryState_supported_label (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (returned) (value : Prefix w) (reference : Reference.Index)
    (nontrivial : 1 < modulus base w capacity baseCount empty input
      (callerStore base w capacity baseCount empty returned.1))
    (nonzero :
      ((entryState base w capacity baseCount empty services input environment Reference state).block
        returned).matrix (basis base w capacity baseCount empty value, reference)
          (basis base w capacity baseCount empty value, reference) ≠ 0) :
    value = entryLabel base w capacity baseCount empty input returned.1 := by
  apply basis_injective base w capacity baseCount empty
  by_contra different
  exact nonzero (entryState_diagonal base w capacity baseCount empty services input
    environment Reference state returned _ reference nontrivial different)

/-- N zero at the first body's actual entry follows through the same paid modulus record. -/
lemma entryState_normal_zero (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (returned) (value : Prefix w) (reference : Reference.Index)
    (nontrivial : 1 < modulus base w capacity baseCount empty input
      (callerStore base w capacity baseCount empty returned.1))
    (nonzero :
      ((entryState base w capacity baseCount empty services input environment Reference state).block
        returned).matrix (basis base w capacity baseCount empty value, reference)
          (basis base w capacity baseCount empty value, reference) ≠ 0) :
    (Window.Control.normalBit (w + 1)).get value.2 = false := by
  rw [entryState_supported_label base w capacity baseCount empty services input
    environment Reference state returned value reference nontrivial nonzero]
  exact entryLabel_normal base w capacity baseCount empty input returned.1

/-- The same complete body is enclosed by both real modulus loads and the actual scratch removal. -/
lemma scope_execute
    (body : Circuit (StoredWordInput.model services)
      (scratchCtx base w capacity baseCount empty) (scratchCtx base w capacity baseCount empty))
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (context base w capacity baseCount empty) Reference
      (services.HiddenState × History)) :
    (scope base w capacity baseCount empty services input body).execute
      environment Reference state =
      State.popWorkspace (scratchKey base w capacity baseCount empty) .bit
        (context base w capacity baseCount empty).canonicalFreshKey_fresh
        (((load base w capacity baseCount empty services input).execute environment Reference
          (body.execute environment Reference
            ((load base w capacity baseCount empty services input).execute environment Reference
              (state.pushWorkspace (scratchKey base w capacity baseCount empty) .bit
                (context base w capacity baseCount empty).canonicalFreshKey_fresh)))).mapHistory
                  (fun history => (history.1, (history.2.1.1.1,
                    (history.2.1.1.2, (history.2.1.2, history.2.2)))))) :=
  StoredWordScope.hybridCode_execute (QubitLayout.canonical (prefixEncoding w).width)
    (complete_wires base w capacity baseCount empty) (modulusWord w)
    (modulusRead base w capacity baseCount empty input)
    (scratchKey base w capacity baseCount empty)
    (context base w capacity baseCount empty).canonicalFreshKey_fresh body
    environment Reference state

end
end Factory.Prepared.Seed
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
