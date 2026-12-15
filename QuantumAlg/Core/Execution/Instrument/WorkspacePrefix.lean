/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Prefix.Embedding
import all QuantumAlg.Core.Execution.Context.Embedding.Selection.Values
import all QuantumAlg.Core.Execution.Context.Layout
import all QuantumAlg.Core.Execution.Context.Embedding.Blocks
import all QuantumAlg.Core.Execution.State.Coordinates
import all QuantumAlg.Core.Execution.Instrument.Basic

/-!
# Actual strict instruments beside an unchanged classical workspace prefix

Every added cell remains in the complete classical frame. The real source split, returned
records and physical basis transport retain Hidden, old History, actual Path and arbitrary
Reference. The existing strict Code is embedded with the same interpreter and allocation rule.
-/

namespace QuantumAlg.Execution.Instrument.WorkspacePrefix
noncomputable section
open Execution ClassicalWorkspace Execution.Instrument
open scoped BigOperators
variable {outer inner : RuntimeCtx .quantum}
  (extension : ClassicalWorkspace.WorkspacePrefix outer inner)

lemma wires (extension : ClassicalWorkspace.WorkspacePrefix outer inner) :
    outer.quantumLayout.wires = inner.quantumLayout.wires := by
  rw [RuntimeCtx.quantumLayout_wires, RuntimeCtx.quantumLayout_wires]
  exact extension.quantumWires.symm

lemma position (index : Fin outer.systemCount) :
    extension.contextEmbedding.position index =
      positionsOfEqualWires outer.quantumLayout inner.quantumLayout (wires extension) index := by
  have actual := extension.contextEmbedding.contextEmbedding_position_wire index
  change inner.quantumLayout.wire (extension.contextEmbedding.position index) =
    outer.quantumLayout.wire index at actual
  apply inner.quantumLayout.identityInjective
  exact (congrArg QuantumWire.identity actual).trans
    (congrArg QuantumWire.identity
      (wireAtCorrespondingPosition outer.quantumLayout inner.quantumLayout (wires extension)
        index)).symm

lemma joined_basis (value : outer.register.Index)
    (frame : extension.contextEmbedding.frame.register.Index) :
    extension.contextEmbedding.basis.symm (value, frame) =
      basisOfEqualWires outer.quantumLayout inner.quantumLayout (wires extension) value := by
  funext target
  obtain ⟨index, rfl⟩ :=
    (positionsOfEqualWires outer.quantumLayout inner.quantumLayout (wires extension)).surjective
      target
  apply Fin.ext
  have actual := extension.contextEmbedding.contextEmbedding_join_local_value value frame index
  have same := congrArg (fun selected =>
    (extension.contextEmbedding.basis.symm (value, frame) selected).val) (position extension index)
  have physical := basisOfEqualWires_value outer.quantumLayout inner.quantumLayout
    (wires extension) value index
  exact (same.symm.trans actual).trans physical.symm

lemma reference_join (Reference : Register) (value : outer.register.Index)
    (frame : extension.contextEmbedding.frame.register.Index) (reference : Reference.Index) :
    (extension.contextEmbedding.referenceBasis Reference).symm (value, (frame, reference)) =
      (basisOfEqualWires outer.quantumLayout inner.quantumLayout (wires extension) value,
        reference) := by
  change (extension.contextEmbedding.basis.symm (value, frame), reference) = _
  exact Prod.ext (joined_basis extension value frame) rfl

/-- Only the actual complete classical labels are reassociated; no frame value is discarded. -/
def sourceLabels (Hidden History : Type) :
    (Store inner × (Hidden × History)) ≃
      (Store outer × (Hidden × (Store extension.contextEmbedding.frame × History))) :=
  (extension.contextEmbedding.record (Hidden × History)).trans {
    toFun := fun entry => (entry.1, (entry.2.2.1, (entry.2.1, entry.2.2.2)))
    invFun := fun entry => (entry.1, (entry.2.2.1, (entry.2.1, entry.2.2.2)))
    left_inv := by intro entry; rfl
    right_inv := by intro entry; rfl }

lemma sourceInput_entry {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel} (Reference : Register)
    {History : Type} [Fintype History]
    (state : State inner Reference (services.HiddenState × History))
    (result : Store outer × (services.HiddenState ×
      (Store extension.contextEmbedding.frame × History)))
    (row column : (outer.register.prod
      (extension.contextEmbedding.frame.register.prod Reference)).Index) :
    ((ContextEmbedding.sourceInput (model := .quantum gates oracles operations services)
      extension.contextEmbedding Reference state).block result).matrix row column =
      (state.block ((sourceLabels extension services.HiddenState History).symm result)).matrix
        ((extension.contextEmbedding.referenceBasis Reference).symm row)
        ((extension.contextEmbedding.referenceBasis Reference).symm column) := by
  classical
  let arrange := fun entry : Store outer × (Store extension.contextEmbedding.frame ×
      (services.HiddenState × History)) =>
    (entry.1, (entry.2.2.1, (entry.2.1, entry.2.2.2)))
  have first := ExecutionState.coordinate_reindex_mapClassical
    (state.mapClassical (extension.contextEmbedding.record (services.HiddenState × History)))
    (extension.contextEmbedding.referenceBasis Reference) arrange
  have second := ExecutionState.executionState_mapClassical_comp state
    (extension.contextEmbedding.record (services.HiddenState × History)) arrange
  have sourceSame : ContextEmbedding.sourceInput
      (model := .quantum gates oracles operations services)
      extension.contextEmbedding Reference state =
      (((state.mapClassical
        (extension.contextEmbedding.record (services.HiddenState × History))).reindex
          (extension.contextEmbedding.referenceBasis Reference)).mapClassical arrange) := by
    unfold ContextEmbedding.sourceInput ContextEmbedding.split
    apply Circuit.pushforward_congr
    apply congrArg (fun output : ExecutionState
      (Store outer × (Store extension.contextEmbedding.frame × (services.HiddenState × History)))
      (inner.register.prod Reference) =>
        output.reindex (extension.contextEmbedding.referenceBasis Reference))
    exact Circuit.pushforward_congr rfl _
  have actual : ContextEmbedding.sourceInput (model := .quantum gates oracles operations services)
      extension.contextEmbedding Reference state =
      (state.mapClassical (sourceLabels extension services.HiddenState History)).reindex
        (extension.contextEmbedding.referenceBasis Reference) := by
    refine sourceSame.trans (first.trans (congrArg (fun output : ExecutionState
      (Store outer × (services.HiddenState × (Store extension.contextEmbedding.frame × History)))
      (inner.register.prod Reference) =>
        output.reindex (extension.contextEmbedding.referenceBasis Reference)) ?_))
    exact second.trans (Circuit.pushforward_congr rfl _)
  refine (congrArg (fun output : State outer
    (extension.contextEmbedding.frame.register.prod Reference)
    (services.HiddenState × (Store extension.contextEmbedding.frame × History)) =>
      (output.block result).matrix row column) actual).trans ?_
  exact ExecutionState.coordinate_transport_entry state
    (sourceLabels extension services.HiddenState History)
    (extension.contextEmbedding.referenceBasis Reference) result row column

lemma frame_basis_unique (left right : extension.contextEmbedding.frame.register.Index) :
    left = right := by
  have count : extension.contextEmbedding.frame.systemCount = 0 := by
    change extension.residentFrame.quantumWires.length = 0
    exact congrArg List.length extension.residentFrame_quantumWires
  funext index
  exact Fin.elim0 (Fin.cast count index)

lemma split_basis (value : inner.register.Index) :
    (extension.contextEmbedding.basis value).1 =
      (basisOfEqualWires outer.quantumLayout inner.quantumLayout (wires extension)).symm value := by
  have actual := joined_basis extension (extension.contextEmbedding.basis value).1
    (extension.contextEmbedding.basis value).2
  have moved := congrArg
    (basisOfEqualWires outer.quantumLayout inner.quantumLayout (wires extension)).symm actual
  simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using moved.symm

/-- Transport only the existing matrix along the same complete physical wire values. -/
def placedMatrix (matrix : HilbertOperator outer.register) : HilbertOperator inner.register :=
  matrix.submatrix
    (basisOfEqualWires outer.quantumLayout inner.quantumLayout (wires extension)).symm
    (basisOfEqualWires outer.quantumLayout inner.quantumLayout (wires extension)).symm

lemma reference_matrix (Reference : Register) (matrix : HilbertOperator outer.register) :
    (Execution.Instrument.referenceLift
      (extension.contextEmbedding.frame.register.prod Reference) matrix).submatrix
        (extension.contextEmbedding.referenceBasis Reference)
        (extension.contextEmbedding.referenceBasis Reference) =
      Execution.Instrument.referenceLift Reference (placedMatrix extension matrix) := by
  classical
  ext row column
  rcases row with ⟨row, rowRef⟩
  rcases column with ⟨column, columnRef⟩
  have frameSame := frame_basis_unique extension (extension.contextEmbedding.basis row).2
    (extension.contextEmbedding.basis column).2
  have same : ((extension.contextEmbedding.basis row).2, rowRef) =
      ((extension.contextEmbedding.basis column).2, columnRef) ↔ rowRef = columnRef := by
    constructor
    · exact fun equal => congrArg Prod.snd equal
    · exact fun equal => Prod.ext frameSame equal
  change matrix (extension.contextEmbedding.basis row).1
      (extension.contextEmbedding.basis column).1 *
      (if ((extension.contextEmbedding.basis row).2, rowRef) =
        ((extension.contextEmbedding.basis column).2, columnRef) then 1 else 0) =
    matrix ((basisOfEqualWires outer.quantumLayout inner.quantumLayout
      (wires extension)).symm row) ((basisOfEqualWires outer.quantumLayout inner.quantumLayout
      (wires extension)).symm column) * (if rowRef = columnRef then 1 else 0)
  rw [split_basis, split_basis]
  simp only [same]

lemma mapBlocks_equiv {C D : Type} [Fintype C] {R : Register} (labels : C ≃ D)
    (blocks : C → HilbertOperator R) (returned : D) :
    mapClassicalBlocks labels blocks returned = blocks (labels.symm returned) := by
  classical
  unfold mapClassicalBlocks
  simp only [← Equiv.eq_symm_apply]
  simp

def arrangeOutput (Hidden History Path : Type) :
    (Store outer × (Hidden × ((Store extension.contextEmbedding.frame × History) × Path))) ≃
      (Store outer × (Store extension.contextEmbedding.frame × (Hidden × (History × Path)))) where
  toFun entry :=
    (entry.1, (entry.2.2.1.1, (entry.2.1, (entry.2.2.1.2, entry.2.2.2))))
  invFun entry :=
    (entry.1, (entry.2.2.1, ((entry.2.1, entry.2.2.2.1), entry.2.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

def outputLabels (Hidden History Path : Type) :
    (Store inner × (Hidden × (History × Path))) ≃
      (Store outer × (Hidden × ((Store extension.contextEmbedding.frame × History) × Path))) :=
  (extension.contextEmbedding.record (Hidden × (History × Path))).trans
    (arrangeOutput extension Hidden History Path).symm

lemma embedded_entry {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    (body : Circuit (.quantum gates oracles operations services) outer outer false)
    (Reference : Register) {History : Type} [Fintype History]
    (blocks : (Store outer × (services.HiddenState ×
      ((Store extension.contextEmbedding.frame × History) × body.Path))) →
      HilbertOperator (outer.register.prod
        (extension.contextEmbedding.frame.register.prod Reference)))
    (returned : Store inner × (services.HiddenState × (History × body.Path))) :
    ContextEmbedding.embeddedBlocks extension.contextEmbedding body Reference blocks returned =
      (blocks (outputLabels extension services.HiddenState History body.Path returned)).submatrix
        (extension.contextEmbedding.referenceBasis Reference)
        (extension.contextEmbedding.referenceBasis Reference) := by
  change (mapClassicalBlocks
    (extension.contextEmbedding.record (services.HiddenState × (History × body.Path))).symm
      (mapClassicalBlocks (arrangeOutput extension services.HiddenState History body.Path)
        blocks) returned).submatrix (extension.contextEmbedding.referenceBasis Reference)
      (extension.contextEmbedding.referenceBasis Reference) = _
  rw [mapBlocks_equiv, mapBlocks_equiv]
  rfl

lemma sandwich_reindex {R S : Register} (basis : R.Index ≃ S.Index)
    (operator density : HilbertOperator S) :
    (operator * density * operator.conjTranspose).submatrix basis basis =
      operator.submatrix basis basis * density.submatrix basis basis *
        (operator.submatrix basis basis).conjTranspose := by
  have first := (Matrix.submatrix_mul_equiv (operator * density) operator.conjTranspose
    basis basis basis).symm
  have left := (Matrix.submatrix_mul_equiv operator density basis basis basis).symm
  have right := (Matrix.conjTranspose_submatrix operator basis basis).symm
  exact first.trans (congrArg₂ (fun a b => a * b) left right)

lemma source_density {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel} (Reference : Register)
    {History : Type} [Fintype History]
    (state : State inner Reference (services.HiddenState × History))
    (entry : Store outer × (services.HiddenState ×
      (Store extension.contextEmbedding.frame × History))) :
    ((ContextEmbedding.sourceInput (model := .quantum gates oracles operations services)
      extension.contextEmbedding Reference state).block entry).matrix.submatrix
        (extension.contextEmbedding.referenceBasis Reference)
        (extension.contextEmbedding.referenceBasis Reference) =
      (state.block ((sourceLabels extension services.HiddenState History).symm entry)).matrix := by
  ext row column
  have actual := sourceInput_entry (gates := gates) (oracles := oracles)
    (operations := operations) (services := services) extension Reference state entry
    (extension.contextEmbedding.referenceBasis Reference row)
    (extension.contextEmbedding.referenceBasis Reference column)
  simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using actual

def placedRecord {Outcome Path : Type} (record : Store outer → Outcome → Store outer × Path)
    (original : Store inner) (outcome : Outcome) : Store inner × Path :=
  let before := extension.contextEmbedding.store original
  let after := record before.1 outcome
  (extension.contextEmbedding.store.symm (after.1, before.2), after.2)

lemma retained_transport {services : ClassicalOracleModel} {Outcome History Path : Type}
    (record : Store outer → Outcome → Store outer × Path)
    (original : Store inner × (services.HiddenState × History)) (outcome : Outcome) :
    (outputLabels extension services.HiddenState History Path).symm
      (Execution.Instrument.retainedRecord (services := services) record
        (sourceLabels extension services.HiddenState History original) outcome) =
      Execution.Instrument.retainedRecord (services := services)
        (placedRecord extension record) original outcome := by
  rfl

def childBlocks {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel} {Outcome : Type}
    [Fintype Outcome] (body : Circuit (.quantum gates oracles operations services) outer outer
      false)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (actual : Instrument body Outcome environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State inner Reference (services.HiddenState × History))
    (returned : Store outer × (services.HiddenState ×
      ((Store extension.contextEmbedding.frame × History) × body.Path))) :
    HilbertOperator (outer.register.prod
      (extension.contextEmbedding.frame.register.prod Reference)) := by
  classical
  exact ∑ original : Store outer × (services.HiddenState ×
      (Store extension.contextEmbedding.frame × History)), ∑ outcome : Outcome,
    if retainedRecord (services := services) actual.record original outcome = returned then
      referenceLift (extension.contextEmbedding.frame.register.prod Reference)
        (actual.operator original.1 outcome) *
      ((ContextEmbedding.sourceInput (model := .quantum gates oracles operations services)
        extension.contextEmbedding Reference state).block original).matrix *
      (referenceLift (extension.contextEmbedding.frame.register.prod Reference)
        (actual.operator original.1 outcome)).conjTranspose
    else 0

end
end QuantumAlg.Execution.Instrument.WorkspacePrefix

namespace QuantumAlg.Execution
noncomputable section
open ClassicalWorkspace Instrument Instrument.WorkspacePrefix
open scoped BigOperators
variable {outer inner : RuntimeCtx .quantum}
  (extension : ClassicalWorkspace.WorkspacePrefix outer inner)

/-- The existing actual strict child retains every full record beside the actual live prefix. -/
def Instrument.embedWorkspacePrefix {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel} {Outcome : Type}
    [Fintype Outcome]
    {body : Circuit (.quantum gates oracles operations services) outer outer false}
    {environment : (ExecutionModel.quantum gates oracles operations services).Environment}
    (actual : Instrument body Outcome environment) :
    Instrument (Circuit.embed (allowAllocation := true) extension.contextEmbedding body)
      Outcome environment where
  record := placedRecord extension actual.record
  operator original outcome :=
    placedMatrix extension (actual.operator (extension.contextEmbedding.store original).1 outcome)
  blocks := by
    intro Reference History _ state returned
    classical
    have child : (fun result => ((body.execute environment
        (extension.contextEmbedding.frame.register.prod Reference)
        (ContextEmbedding.sourceInput (model := .quantum gates oracles operations services)
          extension.contextEmbedding Reference state)).block result).matrix) =
        childBlocks extension body environment actual Reference state := by
      funext result
      refine (actual.blocks (extension.contextEmbedding.frame.register.prod Reference)
        (ContextEmbedding.sourceInput (model := .quantum gates oracles operations services)
          extension.contextEmbedding Reference state) result).trans ?_
      unfold childBlocks
      apply Finset.sum_congr rfl
      intro original _
      apply Finset.sum_congr rfl
      intro outcome _
      exact Execution.ite_decisions _ _ _ _
    have full := ContextEmbedding.embeddedBlocks_actual extension.contextEmbedding body environment
      Reference state _ child
    refine (congrFun full returned).trans
      ((embedded_entry extension body Reference _ returned).trans ?_)
    ext row column
    simp only [childBlocks, Matrix.submatrix_apply, Matrix.sum_apply]
    symm
    refine Fintype.sum_equiv (sourceLabels extension services.HiddenState History) _ _ ?_
    intro original
    apply Finset.sum_congr rfl
    intro outcome _
    have transport := retained_transport extension (services := services) actual.record original
      outcome
    have same : retainedRecord (services := services) actual.record
        (sourceLabels extension services.HiddenState History original) outcome =
        outputLabels extension services.HiddenState History body.Path returned ↔
        retainedRecord (services := services) (placedRecord extension actual.record) original
          outcome = returned := by
      constructor
      · intro equal
        have moved := congrArg
          (outputLabels extension services.HiddenState History body.Path).symm equal
        exact transport.symm.trans (moved.trans (Equiv.symm_apply_apply _ _))
      · intro equal
        apply (outputLabels extension services.HiddenState History body.Path).symm.injective
        exact transport.trans (equal.trans (Equiv.symm_apply_apply _ _).symm)
    by_cases kept : retainedRecord (services := services)
        (placedRecord extension actual.record) original outcome = returned
    · have oldKept := same.mpr kept
      simp only [kept, oldKept, ite_true]
      have operatorSame := reference_matrix extension Reference
        (actual.operator (extension.contextEmbedding.store original.1).1 outcome)
      have densitySame := source_density (gates := gates) (oracles := oracles)
        (operations := operations) (services := services) extension Reference state
        (sourceLabels extension services.HiddenState History original)
      simp only [Equiv.symm_apply_apply] at densitySame
      have normalized := (sandwich_reindex (extension.contextEmbedding.referenceBasis Reference)
        (referenceLift (extension.contextEmbedding.frame.register.prod Reference)
          (actual.operator (extension.contextEmbedding.store original.1).1 outcome))
        ((ContextEmbedding.sourceInput (model := .quantum gates oracles operations services)
          extension.contextEmbedding Reference state).block
            (sourceLabels extension services.HiddenState History original)).matrix).trans
        (congrArg₂ (fun (k ρ : HilbertOperator (inner.register.prod Reference)) =>
          k * ρ * k.conjTranspose) operatorSame densitySame)
      exact (congrArg (fun matrix : HilbertOperator (inner.register.prod Reference) =>
        matrix row column) normalized).symm
    · have oldNot : ¬retainedRecord (services := services) actual.record
          (sourceLabels extension services.HiddenState History original) outcome =
          outputLabels extension services.HiddenState History body.Path returned :=
        fun equal => kept (same.mp equal)
      simp only [kept, oldNot, ite_false, Matrix.zero_apply]

end
end QuantumAlg.Execution
