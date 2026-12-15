/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Semantics
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Seed.Execution
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime.Correctness
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Coordinates.Bases.Order
import all QuantumAlg.Util.Nat.SuccessParameters
import all QuantumAlg.Core.Execution.State.Support
import all QuantumAlg.Core.Execution.Random.Kernel


/-!
# Canonical five-array values from the same actual preparation and seed

Positive sources are retained through the real random record, both owned
preparations, paid coordinate loading, resident seeding, the modulus scratch
and five lexical arrays. The actual runtime builder supplies the canonical
values of the original signed rows. Original validity is used on the same
positive source block. Arbitrary Reference and full chronological History remain.
-/

namespace QuantumAlg

open Execution EncodedBit ClassicalRoutines.EllipticCurve

noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A

private lemma mapped_source {C D : Type} [Fintype C] [Fintype D]
    {R S Reference : Register} (sameRegister : R = S) (decision : DecidableEq D)
    (state : ExecutionState C (R.prod Reference)) (update : C → D) (returned : D)
    (positive : 0 < ((Eq.mp (congrArg
      (fun register : Register => ExecutionState D (register.prod Reference)) sameRegister)
      (@ExecutionState.mapClassical C D _ _ _ decision state update)).block returned).mass) :
    ∃ original, update original = returned ∧ 0 < (state.block original).mass := by
  cases sameRegister
  exact (@ExecutionState.mapClassical_block_mass_pos_iff C D _ _ decision
    (R.prod Reference) state update returned).mp positive

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity : Nat}

/-- Every live large-branch result carries its same actual sampled table Store. -/
private lemma classical_supported_tables (baseCount : Nat)
    (witness : Input.Witness width capacity)
    (input : CInputRef ctx (Input.shape width capacity))
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (validInput : ∀ entry, 0 < (state.block entry).mass →
      Input.valid witness (entry.1.read input))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff capacity)
    (returned)
    (positive : 0 < (((SmallOrder.Preparation.code (model := model) baseCount input).execute
      environment Reference state).block returned).mass) :
    WindowTables.Outer.Preparation.Signed.Constants
        (SmallOrder.Preparation.tableFrame ctx width capacity baseCount) witness.curve returned.1 ∧
      WindowTables.Outer.Preparation.Signed.pairedRows witness.curve
        (SmallOrder.Preparation.tableFrame ctx width capacity baseCount)
        witness.instanceData.basePoint witness.instanceData.targetPoint returned.1 := by
  obtain ⟨step, equation, correct, _distribution⟩ :=
    SmallOrder.Preparation.code_large_sampleRecord (model := model)
      baseCount witness input environment large
  rw [equation Reference state validInput] at positive
  let update : (Store ctx × (model.HiddenState × History)) × CShape.Value (.bits capacity) →
      Store (SmallOrder.Preparation.post ctx width capacity baseCount) ×
        (model.HiddenState × (History ×
          (SmallOrder.Preparation.code (model := model) baseCount input).Path)) := fun entry =>
    let result := step (entry.1.1, entry.1.2.1) entry.2
    (result.1.1, (result.1.2, (entry.1.2.2, result.2)))
  obtain ⟨original, same, originalPositive⟩ := mapped_source
    (C := (Store ctx × (model.HiddenState × History)) × CShape.Value (.bits capacity))
    (D := Store (SmallOrder.Preparation.post ctx width capacity baseCount) ×
      (model.HiddenState × (History ×
        (SmallOrder.Preparation.code (model := model) baseCount input).Path)))
    (R := ctx.register)
    (S := (SmallOrder.Preparation.post ctx width capacity baseCount).register)
    (Reference := Reference)
    (SmallOrder.Preparation.post_register ctx width capacity baseCount).symm
    _ (kernelChoice state (fun _ => BitWord.Random.uniformBits capacity))
    update returned positive
  have live := kernelChoice_source_mass_pos state (fun _ => BitWord.Random.uniformBits capacity)
    original.1 original.2 originalPositive
  have actual := correct (original.1.1, original.1.2.1) original.2
    (validInput original.1 live)
  have stores := congrArg Prod.fst same
  change (step (original.1.1, original.1.2.1) original.2).1.1 = returned.1 at stores
  rw [← stores]
  exact ⟨actual.1, actual.2.1⟩



/-- A unitary followed by its full record map preserves support of the actual source. -/
private lemma unitary_map_support {ctx : RuntimeCtx .quantum} {Reference : Register}
    {H K : Type} [Fintype H] [Fintype K] (decision : DecidableEq (Store ctx × K))
    (state : State ctx Reference H)
    (operator : Store ctx × H → UnitaryOperator (ctx.register.prod Reference))
    (update : Store ctx × H → Store ctx × K) (property : Store ctx → Prop)
    (established : ∀ original, 0 < (state.block original).mass → property (update original).1)
    (returned : Store ctx × K)
    (positive : 0 < ((@ExecutionState.mapClassical _ _ _ _ _ decision
      (state.applyUnitary operator) update).block returned).mass) : property returned.1 := by
  obtain ⟨original, same, supported⟩ :=
    (@ExecutionState.mapClassical_block_mass_pos_iff _ _ _ _ decision _
      (state.applyUnitary operator) update returned).mp positive
  rw [ExecutionState.applyUnitary_block_mass] at supported
  exact (congrArg (fun result => property result.1) same).mp (established original supported)

/-- The real paid bit copies and mask preserve every predicate of the entire caller Store. -/
private lemma paid_supported_property {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : Gate.ClassicalMask.OwnedTarget ctx width) (inputs : Fin width → CInputRef ctx .bit)
    (services : ClassicalOracleModel) (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (property : Store ctx → Prop)
    (established : ∀ original, 0 < (state.block original).mass → property original.1)
    (returned)
    (positive : 0 < (((Gate.ClassicalMask.paidCode target inputs .empty services).execute
      environment Reference state).block returned).mass) : property returned.1 := by
  obtain ⟨path, equation⟩ := Gate.ClassicalMask.paidCode_execute
    target inputs .empty services environment
  rw [equation Reference state] at positive
  exact unitary_map_support _ state _
    (fun entry => (entry.1, (entry.2.1, (entry.2.2, path entry.1))))
    property established returned positive


/-- A real lexical push transports a Store predicate from its same positive source. -/
private lemma workspace_supported_property {ctx : RuntimeCtx .quantum} {Reference : Register}
    {History : Type} [Fintype History] (state : State ctx Reference History)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (property : Store ctx → Prop)
    (established : ∀ original, 0 < (state.block original).mass → property original.1)
    (returned)
    (positive : 0 < ((state.pushWorkspace key shape fresh).block returned).mass) :
    property (Store.popWorkspace key shape fresh returned.1) := by
  change 0 < ((state.mapClassical fun entry =>
    (entry.1.pushWorkspace key shape fresh, entry.2)).block returned).mass at positive
  obtain ⟨original, same, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff _ _ returned).mp positive
  have stores := congrArg (fun result => Store.popWorkspace key shape fresh result.1) same
  rw [Store.popWorkspace_pushWorkspace] at stores
  exact (congrArg property stores).mp (established original supported)

/-- The paid modulus loader preserves every property of the actual caller Store. -/
private lemma load_supported_property {Data : Type} {encoding : BinaryLabelEncoding Data}
    {n : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : EncodedBit.Word encoding n) (input : CInputRef ctx (.unsignedWord n))
    (key : StorageKey) (fresh : key ∉ ctx.keys)
    (environment : (EncodedBit.StoredWordInput.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (EncodedBit.StoredWordScope.workCtx key fresh) Reference
      (services.HiddenState × History))
    (property : Store ctx → Prop)
    (established : ∀ original, 0 < (state.block original).mass →
      property (Store.popWorkspace key .bit fresh original.1))
    (returned)
    (positive : 0 < (((EncodedBit.StoredWordScope.load
      physical sameWires target input key fresh).execute
      environment Reference state).block returned).mass) :
    property (Store.popWorkspace key .bit fresh returned.1) := by
  unfold EncodedBit.StoredWordScope.load at positive
  rw [EncodedBit.StoredWordInput.code_execute_original physical
    (EncodedBit.StoredWordScope.scoped_wires physical sameWires key fresh) target
    (EncodedBit.StoredWordScope.source input key fresh)
    (EncodedBit.StoredWordScope.scratch key fresh)
    (EncodedBit.StoredWordScope.source_separate input key fresh) environment Reference state]
      at positive
  apply unitary_map_support _ state _ _
    (fun store => property (Store.popWorkspace key .bit fresh store)) ?_ returned positive
  intro original supported
  have preserves : Store.popWorkspace key .bit fresh
      (EncodedBit.StoredWordScope.loadRecord (services := services)
        physical sameWires target input key fresh original.1).1 =
      Store.popWorkspace key .bit fresh original.1 := by
    apply Store.store_eq_of_storage_reads
    intro observed read
    rw [Store.read_popWorkspace_underWorkspace, Store.read_popWorkspace_underWorkspace]
    exact EncodedBit.StoredWordScope.loadRecord_other physical sameWires target input key fresh
      original.1 (.storage read)
  exact (congrArg property preserves).mpr (established original supported)

/-- Actual sequential support is transported with the complete reassociated record. -/
private lemma sequence_supported_property {services : ClassicalOracleModel}
    {outer inner : RuntimeCtx .quantum}
    (first : Circuit (StoredWordInput.model services) outer inner)
    (last : Circuit (StoredWordInput.model services) inner inner)
    (environment : (StoredWordInput.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History))
    (property : Store inner → Prop)
    (firstSupport : ∀ original,
      0 < ((first.execute environment Reference state).block original).mass → property original.1)
    (lastSupport : ∀ {H : Type} [Fintype H]
      (source : State inner Reference (services.HiddenState × H)),
      (∀ original, 0 < (source.block original).mass → property original.1) →
      ∀ returned, 0 < ((last.execute environment Reference source).block returned).mass →
        property returned.1)
    (returned)
    (positive : 0 < (((first.seq last).execute environment Reference state).block returned).mass) :
    property returned.1 := by
  rw [Circuit.execute_seq] at positive
  exact State.supported_store_mapHistory
    (last.execute environment Reference (first.execute environment Reference state))
    (fun history => (history.1, (history.2.1.1, (history.2.1.2, history.2.2))))
    property (lastSupport _ firstSupport) returned positive

open EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank.Factory.Prepared

/-- The real resident seed preserves every predicate of the same caller Store. -/
private lemma resident_supported_property (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape w capacity))
    (environment : (StoredWordInput.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (context base w capacity baseCount empty) Reference
      (services.HiddenState × History))
    (property : Store (context base w capacity baseCount empty) → Prop)
    (established : ∀ original, 0 < (state.block original).mass → property original.1)
    (returned)
    (positive : 0 < (((Seed.code base w capacity baseCount empty services input).execute
      environment Reference state).block returned).mass) : property returned.1 := by
  obtain ⟨path, equation⟩ :=
    Seed.code_execute base w capacity baseCount empty services input environment
  rw [equation Reference state] at positive
  exact unitary_map_support _ state _
    (fun entry => (entry.1, (entry.2.1, (entry.2.2, path entry.1)))) property
    established returned positive

/-- Each actual fresh workspace has a positive original source and its exact pushed Store. -/
private lemma workspace_positive_source {ctx : RuntimeCtx .quantum} {Reference : Register}
    {History : Type} [Fintype History] (state : State ctx Reference History)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys) (returned)
    (positive : 0 < ((state.pushWorkspace key shape fresh).block returned).mass) :
    ∃ original, 0 < (state.block original).mass ∧
      original.1.pushWorkspace key shape fresh = returned.1 := by
  change 0 < ((state.mapClassical fun entry =>
    (entry.1.pushWorkspace key shape fresh, entry.2)).block returned).mass at positive
  obtain ⟨original, same, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff _ _ returned).mp positive
  exact ⟨original, supported, congrArg Prod.fst same⟩


end
end QuantumAlg

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables

open Execution ClassicalRoutines.EllipticCurve

noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A

private lemma transported_constants {kind : ProblemKind} {outer inner : RuntimeCtx kind}
    {width rows : Nat} (frame : WindowTables.Outer.Frame outer width rows)
    (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (lift : ClassicalWorkspace.Transport outer inner) (before : Store outer) (after : Store inner)
    (reads : lift.ReadsAs before after)
    (constants : WindowTables.Outer.Preparation.Signed.Constants frame curve before) :
    WindowTables.Outer.Preparation.Signed.Constants (frame.transport lift) curve after := by
  constructor
  · exact (reads (ClassicalRoutines.Modular.NativePower.wordRead frame.modulus)).trans
      constants.modulus
  · exact (congrArg CShape.Value.toNat
      (reads (.storage frame.zero.toCStorageRef))).trans constants.zero
  · exact (congrArg CShape.Value.toNat
      (reads (.storage frame.one.toCStorageRef))).trans constants.one
  · change ((after.read (lift.liftInput (.storage frame.curveA.toCStorageRef))).toNat :
      ZMod curve.field.modulus) = curve.curve.a
    rw [reads]
    exact constants.curveA

private lemma transported_rows {kind : ProblemKind} {outer inner : RuntimeCtx kind}
    {width baseCount : Nat} (frame : WindowTables.Outer.Frame outer width (2 * (baseCount + 1)))
    (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (lift : ClassicalWorkspace.Transport outer inner) (before : Store outer) (after : Store inner)
    (reads : lift.ReadsAs before after)
    (first second : AffinePoint curve.curve)
    (rows : WindowTables.Outer.Preparation.Signed.pairedRows curve frame first second before) :
    WindowTables.Outer.Preparation.Signed.pairedRows curve (frame.transport lift)
      first second after := by
  constructor
  · intro index
    change WindowTables.CoordinateValue curve
      (after.read (lift.liftInput (WindowTables.rowRead frame.x
        (WindowTables.firstBaseRows index))))
      (after.read (lift.liftInput (WindowTables.rowRead frame.y
        (WindowTables.firstBaseRows index)))) _
    rw [reads, reads]
    exact rows.1 index
  · intro index
    change WindowTables.CoordinateValue curve
      (after.read (lift.liftInput (WindowTables.rowRead frame.x
        (WindowTables.secondBaseRows index))))
      (after.read (lift.liftInput (WindowTables.rowRead frame.y
        (WindowTables.secondBaseRows index)))) _
    rw [reads, reads]
    exact rows.2 index

open EncodedBit

/-- The same table facts survive the two actual owned quantum preparations. -/
lemma prepared_supported_tables (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (witness : Input.Witness w capacity)
    (input : CInputRef base (Input.shape w capacity))
    (environment : (StoredWordInput.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (validInput : ∀ entry, 0 < (state.block entry).mass →
      Input.valid witness (entry.1.read input))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff capacity)
    (returned)
    (positive : 0 < (((Factory.Prepared.code base w capacity baseCount empty
      services input).execute environment Reference state).block returned).mass) :
    WindowTables.Outer.Preparation.Signed.Constants
        (Factory.Prepared.tableFrame base w capacity baseCount empty)
          witness.curve returned.1 ∧
      WindowTables.Outer.Preparation.Signed.pairedRows witness.curve
        (Factory.Prepared.tableFrame base w capacity baseCount empty)
        witness.instanceData.basePoint witness.instanceData.targetPoint returned.1 := by
  obtain ⟨original, supported, reads⟩ := Factory.Prepared.code_supported_read
    base w capacity baseCount empty services input environment Reference state returned positive
  have actual := classical_supported_tables (model := StoredWordInput.model services)
    baseCount witness input environment Reference state
    validInput large original supported
  exact ⟨transported_constants _ witness.curve
      (Factory.Prepared.transport base w capacity baseCount empty)
      original.1 returned.1 reads actual.1,
    transported_rows _ witness.curve
      (Factory.Prepared.transport base w capacity baseCount empty)
      original.1 returned.1 reads witness.instanceData.basePoint
      witness.instanceData.targetPoint actual.2⟩


/-- The logical table input consists only of the original actual constant and row values. -/
def sourceValues {kind : ProblemKind} {ctx : RuntimeCtx kind} {w capacity baseCount : Nat}
    (frame : WindowTables.Outer.Frame ctx w (2 * (baseCount + 1)))
    (witness : Input.Witness w capacity) (store : Store ctx) : Prop :=
  WindowTables.Outer.Preparation.Signed.Constants frame witness.curve store ∧
    WindowTables.Outer.Preparation.Signed.pairedRows witness.curve frame
      witness.instanceData.basePoint witness.instanceData.targetPoint store

namespace Five

private def supportedTransport {outer inner : RuntimeCtx .quantum} {Reference : Register}
    {H : Type} [Fintype H] (source : State outer Reference H) (target : State inner Reference H)
    (lift : ClassicalWorkspace.Transport outer inner) : Prop :=
  ∀ returned, 0 < (target.block returned).mass →
    ∃ original, 0 < (source.block original).mass ∧ lift.ReadsAs original.1 returned.1

private lemma supportedTransport.push {outer inner : RuntimeCtx .quantum} {Reference : Register}
    {H : Type} [Fintype H] {source : State outer Reference H}
    {target : State inner Reference H} {lift : ClassicalWorkspace.Transport outer inner}
    (before : supportedTransport source target lift) (cell : CShape) :
    supportedTransport source
      (target.pushWorkspace inner.canonicalFreshKey cell inner.canonicalFreshKey_fresh)
      (lift.underWorkspace inner.canonicalFreshKey cell inner.canonicalFreshKey_fresh) := by
  intro returned positive
  obtain ⟨middle, live, same⟩ := workspace_positive_source target inner.canonicalFreshKey cell
    inner.canonicalFreshKey_fresh returned positive
  obtain ⟨original, prior, reads⟩ := before middle live
  refine ⟨original, prior, ?_⟩
  rw [← same]
  exact lift.workspaceTransport_readsAs_pushWorkspace inner.canonicalFreshKey cell
    inner.canonicalFreshKey_fresh reads

/-- Five actual pushes retain a positive original source and every transported original read. -/
lemma pushState_supported_reads (outer : RuntimeCtx .quantum) (width window : Nat)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference History) (returned)
    (positive : 0 < ((pushState (width := width) (window := window)
      Reference state).block returned).mass) :
    ∃ original, 0 < (state.block original).mass ∧
      (transport5 outer width window).ReadsAs original.1 returned.1 := by
  let cell := shape width window
  have start : supportedTransport state state (ClassicalWorkspace.Transport.id outer) :=
    fun record live =>
      ⟨record, live, ClassicalWorkspace.Transport.workspaceTransport_readsAs_id record.1⟩
  have two := (start.push cell).push cell
  have four := (two.push cell).push cell
  exact four.push cell returned positive

end Five

/-- One structural window schedule selects a row from the original two retained families. -/
def rowIndex {baseCount : Nat} (second : Bool) (index : Fin (baseCount + 1)) :
    Fin (2 * (baseCount + 1)) :=
  if second then WindowTables.secondBaseRows index else WindowTables.firstBaseRows index

/-- The theorem-side point is the original signed power-of-two base for that static row. -/
def rowPoint {w capacity baseCount : Nat} (witness : Input.Witness w capacity)
    (second : Bool) (index : Fin (baseCount + 1)) :
    ClassicalAlgorithms.EllipticCurve.Point witness.curve :=
  (2 ^ (16 * index.val)) •
    (if second then -witness.instanceData.targetPoint.toMathlib
      else witness.instanceData.basePoint.toMathlib)

private lemma target_order {w capacity : Nat} (witness : Input.Witness w capacity) :
    addOrderOf witness.instanceData.targetPoint.toMathlib =
      witness.instanceData.subgroupOrder := by
  rw [affinePoint_addOrderOf_eq_orderOf]
  have divides : orderOf witness.instanceData.targetPoint.toGroupPoint ∣
      witness.instanceData.subgroupOrder := by
    rw [witness.instanceData.subgroupOrder_eq_orderOf]
    obtain ⟨scalar, actual⟩ := witness.instanceData.target_mem_span
    rw [← actual]
    exact orderOf_pow_dvd _
  rcases (Nat.dvd_prime witness.instanceData.subgroupOrder_prime).mp divides with one | prime
  · have underlying := congrArg GroupPoint.toMathlib (orderOf_eq_one_iff.mp one)
    change witness.instanceData.targetPoint.toMathlib = 0 at underlying
    exact False.elim (WeierstrassCurve.Affine.Point.some_ne_zero
      witness.instanceData.targetPoint.nonsingular underlying)
  · exact prime

private lemma row_order {w capacity baseCount : Nat} (witness : Input.Witness w capacity)
    (second : Bool) (index : Fin (baseCount + 1))
    (large : 3 < witness.instanceData.subgroupOrder) :
    addOrderOf (rowPoint witness second index) = witness.instanceData.subgroupOrder := by
  apply WindowTables.pow_two_nsmul_addOrderOf _ _ _
    witness.instanceData.subgroupOrder_prime large
  cases second with
  | false =>
      exact (affinePoint_addOrderOf_eq_orderOf witness.curve.curve
        witness.instanceData.basePoint).trans
        witness.instanceData.subgroupOrder_eq_orderOf.symm
  | true =>
      change addOrderOf (-witness.instanceData.targetPoint.toMathlib) = _
      rw [addOrderOf_neg]
      exact target_order witness

private lemma table_fits {w capacity : Nat} (witness : Input.Witness w capacity)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff capacity)
    (window : Nat) (bounded : window ≤ 16) : 2 ^ window < witness.instanceData.subgroupOrder := by
  have scan : SuccessParameters.smallScanBound capacity < witness.instanceData.subgroupOrder :=
    lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.lt_of_not_ge large)
  have size := SuccessParameters.order_gt_65536_of_large capacity
    witness.instanceData.subgroupOrder witness.order_le_capacity scan
  have smaller : 2 ^ window ≤ 65536 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) bounded
  exact lt_of_le_of_lt smaller size

private lemma row_large {w capacity : Nat} (witness : Input.Witness w capacity)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff capacity) :
    3 < witness.instanceData.subgroupOrder := by
  have lower := SuccessParameters.cutoff_lower capacity
  change ¬ witness.instanceData.subgroupOrder ≤ SuccessParameters.subgroupCutoff capacity at large
  omega

end
end Factory.Prepared.Tables
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank

namespace QuantumAlg

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank.Factory.Prepared.Tables

noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A

/-- The actual builder consumes the original supported inputs through all five real pushes. -/
private lemma constructed_tableValue {outer : RuntimeCtx .quantum} {w capacity baseCount : Nat}
    (frame : WindowTables.Outer.Frame outer w (2 * (baseCount + 1)))
    (services : ClassicalOracleModel) (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History))
    (witness : Input.Witness w capacity) (second : Bool) (index : Fin (baseCount + 1))
    (window : Nat) (bounded : window ≤ 16)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff capacity)
    (supplied : ∀ original, 0 < (state.block original).mass → sourceValues frame witness original.1)
    (returned)
    (positive : 0 < ((Five.entryState (window := window) frame (rowIndex second index)
      environment Reference state).block returned).mass) :
    WindowTables.TableFrame.TableValue witness.curve (Five.frameAt (window := window) frame
      (rowIndex second index)) (rowPoint witness second index) returned.1 := by
  apply WindowTables.TableFrame.runtimeCircuit_supported_tableValue
    (model := StoredWordInput.model services)
    (Five.frameAt (window := window) frame (rowIndex second index)) witness.curve
    environment Reference (Five.pushState (width := w) (window := window) Reference state)
    (rowPoint witness second index) witness.instanceData.subgroupOrder
    witness.instanceData.subgroupOrder_prime (row_large witness large)
    (row_order witness second index (row_large witness large))
    (table_fits witness large window bounded) ?_ returned positive
  intro current live
  obtain ⟨original, supported, reads⟩ :=
    Five.pushState_supported_reads outer w window Reference state current live
  have before := supplied original supported
  have constants := transported_constants frame witness.curve (Five.transport5 outer w window)
    original.1 current.1 reads before.1
  have rows := transported_rows frame witness.curve (Five.transport5 outer w window)
    original.1 current.1 reads witness.instanceData.basePoint
      witness.instanceData.targetPoint before.2
  refine ⟨constants.modulus, constants.zero, constants.one, constants.curveA, ?_⟩
  cases second with
  | false => exact rows.1 index
  | true => exact rows.2 index

end
end QuantumAlg

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables

open Execution EncodedBit ClassicalRoutines.EllipticCurve

noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A

/-- The actual paid five-array construction inside the same seeded modulus scope. -/
def entryState (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape w capacity))
    (window : Nat) (row : Fin (2 * (baseCount + 1)))
    (environment : (StoredWordInput.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History)) :=
  Five.entryState (window := window) (scratchFrame base w capacity baseCount empty)
    row environment Reference
    (Seed.entryState base w capacity baseCount empty services input environment Reference state)

variable (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
  (empty : base.quantumWires = []) (services : ClassicalOracleModel)
  (witness : Input.Witness w capacity) (input : CInputRef base (Input.shape w capacity))
  (environment : (StoredWordInput.model services).Environment) (Reference : Register)
  {History : Type} [Fintype History]
  (state : State base Reference (services.HiddenState × History))
  (validInput : ∀ entry, 0 < (state.block entry).mass → Input.valid witness (entry.1.read input))
  (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff capacity)

include validInput large

/-- Loading the same sampled coordinates preserves the returned G5 table inputs. -/
lemma coordinates_supported_tables (returned)
    (positive : 0 < (((Load.withCoordinates base w capacity baseCount empty services input).execute
      environment Reference state).block returned).mass) :
    sourceValues (tableFrame base w capacity baseCount empty) witness returned.1 := by
  let first := Factory.Prepared.code base w capacity baseCount empty services input
  let last := Load.code base w capacity baseCount empty services
  let property := sourceValues (tableFrame base w capacity baseCount empty) witness
  change 0 < (((first.seq last).execute environment Reference state).block returned).mass
    at positive
  rw [Circuit.execute_seq] at positive
  apply State.supported_store_mapHistory
    (last.execute environment Reference (first.execute environment Reference state))
    (fun history => (history.1, (history.2.1.1, (history.2.1.2, history.2.2))))
    property ?_ returned positive
  intro loaded supported
  exact paid_supported_property
    (Gate.ClassicalMask.WordPair.target (Load.windowBank base w capacity baseCount empty)
      (QubitLayout.canonical (prefixEncoding w).width)
      (Window.Initialization.Fields.prefixedWord (Nat.le_succ w) (RuntimeWorkspace.encoding w))
      (Load.positions base w capacity baseCount empty)
      (Load.placement base w capacity baseCount empty))
    (Gate.ClassicalMask.WordPair.inputs (Load.xRead base w capacity baseCount empty)
      (Load.yRead base w capacity baseCount empty)) services environment Reference
    (first.execute environment Reference state) property
    (fun original live => prepared_supported_tables base w capacity baseCount empty services witness
      input environment Reference state validInput large original live) loaded supported

/-- The actual resident seed keeps the same full table Store after the coordinate loader. -/
lemma seeded_supported_tables (returned)
    (positive : 0 < (((Seed.withCoordinates base w capacity baseCount empty services input).execute
      environment Reference state).block returned).mass) :
    sourceValues (tableFrame base w capacity baseCount empty) witness returned.1 := by
  apply sequence_supported_property
    (Load.withCoordinates base w capacity baseCount empty services input)
    (Seed.code base w capacity baseCount empty services input)
    environment Reference state (sourceValues (tableFrame base w capacity baseCount empty) witness)
    ?_ ?_ returned positive
  · exact fun original live => coordinates_supported_tables
      base w capacity baseCount empty services witness input environment Reference state
      validInput large original live
  · intro H finite source established result live
    exact resident_supported_property base w capacity baseCount empty services input
      environment Reference source _ established result live



/-- The actual paid modulus entry retains the original same-preparation table inputs. -/
lemma entry_supported_tables (returned)
    (positive : 0 < ((Seed.entryState base w capacity baseCount empty services input
      environment Reference state).block returned).mass) :
    sourceValues (scratchFrame base w capacity baseCount empty) witness returned.1 := by
  let seeded := (Seed.withCoordinates base w capacity baseCount empty services input).execute
    environment Reference state
  let key := Seed.scratchKey base w capacity baseCount empty
  let fresh := (context base w capacity baseCount empty).canonicalFreshKey_fresh
  let property := sourceValues (tableFrame base w capacity baseCount empty) witness
  have actual : property (Seed.callerStore base w capacity baseCount empty returned.1) := by
    apply load_supported_property (QubitLayout.canonical (prefixEncoding w).width)
      (complete_wires base w capacity baseCount empty) (modulusWord w)
      (Seed.modulusRead base w capacity baseCount empty input) key fresh environment Reference
      (seeded.pushWorkspace key .bit fresh) property ?_ returned positive
    intro original live
    exact workspace_supported_property seeded key .bit fresh property
      (fun original live => seeded_supported_tables base w capacity baseCount empty services witness
        input environment Reference state validInput large original live) original live
  have reads : (scratchTransport base w capacity baseCount empty).ReadsAs
      (Seed.callerStore base w capacity baseCount empty returned.1) returned.1 := by
    intro shape observed
    simpa only [scratchTransport, ClassicalWorkspace.Transport.liftInput_underWorkspace,
      ClassicalWorkspace.Transport.liftInput_id, Seed.scratchInput] using
        (Seed.callerStore_read base w capacity baseCount empty returned.1 observed).symm
  exact ⟨transported_constants _ witness.curve (scratchTransport base w capacity baseCount empty)
      _ _ reads actual.1,
    transported_rows _ witness.curve (scratchTransport base w capacity baseCount empty)
      _ _ reads witness.instanceData.basePoint witness.instanceData.targetPoint actual.2⟩

/-- The same original G5, seed and paid scope produce the complete canonical five-array values. -/
lemma entryState_tableValue (window : Nat) (bounded : window ≤ 16)
    (second : Bool) (index : Fin (baseCount + 1)) (returned)
    (positive : 0 < ((entryState base w capacity baseCount empty services input window
      (rowIndex second index) environment Reference state).block returned).mass) :
    WindowTables.TableFrame.TableValue witness.curve
      (arrayFrame base w capacity baseCount empty window (rowIndex second index))
      (rowPoint witness second index) returned.1 := by
  exact constructed_tableValue (scratchFrame base w capacity baseCount empty)
    services environment Reference
    (Seed.entryState base w capacity baseCount empty services input environment Reference state)
    witness second index window bounded large
    (fun original live => entry_supported_tables base w capacity baseCount empty services witness
      input environment Reference state validInput large original live) returned positive

end
end Factory.Prepared.Tables
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
