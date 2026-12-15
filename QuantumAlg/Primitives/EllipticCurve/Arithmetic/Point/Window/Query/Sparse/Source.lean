/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Semantics
import all QuantumAlg.Core.Execution.State.Support
import all QuantumAlg.Core.Execution.Random.Kernel
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime.Correctness
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Transport
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Tables
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Specification
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Runtime.Canonical

/-! # Actual allocated table values from the original G5 metadata. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse.Source
noncomputable section
open Execution ClassicalWorkspace ClassicalAlgorithms.EllipticCurve ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve.WindowTables EncodedBit.WindowLookup

/-- The actual lexical table cells consume the same original G5 constants and row. -/
lemma allocated_table_values {model : ExecutionModel} [BitWord.Selected model]
    {sourceOuter sourceInner : RuntimeCtx model.kind} {width window rowCount : Nat}
    (frame : Outer.Frame sourceOuter width rowCount) (curve : CurveSpec width)
    (lift : Transport sourceOuter sourceInner)
    (cells : ClassicalWorkspace.Cells sourceInner (Outer.tableShapes width (2 ^ window)))
    (distinct : cells.Distinct) (separated : cells.TransportSeparated lift)
    (row : Fin rowCount) (before : Store sourceOuter) (pushed : Store sourceInner)
    (reads : lift.ReadsAs before pushed) (environment : model.Environment)
    (hidden : model.HiddenState) (point : ClassicalAlgorithms.EllipticCurve.Point curve)
    (order : Nat) (prime : order.Prime) (large : 3 < order)
    (original : addOrderOf point = order) (fits : 2 ^ window < order)
    (constants : Outer.Preparation.Signed.Constants frame curve before)
    (base : CoordinateValue curve (before.read (rowRead frame.x row))
      (before.read (rowRead frame.y row)) point) :
    let table := frame.tableFrame lift cells distinct separated row
    TableFrame.TableValue curve table point
      (table.runtimeRecord (model := model) (window := window)
        curve.field environment (pushed, hidden)).1.1 := by
  let table := frame.tableFrame lift cells distinct separated row
  have loaded : pushed.read (ClassicalRoutines.Modular.NativePower.wordRead table.modulus) =
      .unsignedWord curve.field.extendedWord := by
    change pushed.read (lift.liftInput
      (ClassicalRoutines.Modular.NativePower.wordRead frame.modulus)) = _
    exact (reads _).trans constants.modulus
  have zero : (pushed.read table.zero).toNat = 0 := by
    change (pushed.read (lift.liftInput (.storage frame.zero.toCStorageRef))).toNat = 0
    rw [reads]
    exact constants.zero
  have one : (pushed.read table.one).toNat = 1 := by
    change (pushed.read (lift.liftInput (.storage frame.one.toCStorageRef))).toNat = 1
    rw [reads]
    exact constants.one
  have coefficient : ((pushed.read table.curveA).toNat : ZMod curve.field.modulus) =
      curve.curve.a := by
    change ((pushed.read (lift.liftInput (.storage frame.curveA.toCStorageRef))).toNat :
      ZMod curve.field.modulus) = curve.curve.a
    rw [reads]
    exact constants.curveA
  have source : CoordinateValue curve (pushed.read table.baseX)
      (pushed.read table.baseY) point := by
    change CoordinateValue curve (pushed.read (lift.liftInput (rowRead frame.x row)))
      (pushed.read (lift.liftInput (rowRead frame.y row))) point
    rw [reads, reads]
    exact base
  exact (table.circuitRecord_tableValue (model := model) (window := window)
    curve environment (pushed, hidden) point order prime large original fits
    loaded zero one coefficient source).2


open ClassicalRoutines.EllipticCurve
local instance {A : Type} : DecidableEq A := Classical.decEq A

private lemma mapped_live_source {C D : Type} [Fintype C] [Fintype D]
    {R S Reference : Register} (sameRegister : R = S) (decision : DecidableEq D)
    (state : ExecutionState C (R.prod Reference)) (update : C → D) (returned : D)
    (positive : 0 < ((Eq.mp (congrArg
      (fun register : Register => ExecutionState D (register.prod Reference)) sameRegister)
      (@ExecutionState.mapClassical C D _ _ _ decision state update)).block returned).mass) :
    ∃ original, update original = returned ∧ 0 < (state.block original).mass := by
  cases sameRegister
  exact (@ExecutionState.mapClassical_block_mass_pos_iff C D _ _ decision
    (R.prod Reference) state update returned).mp positive

private lemma mapped_live_store {C H : Type} [Fintype C] [Fintype H]
    {kind : ProblemKind} {targetCtx : RuntimeCtx kind} {R Reference : Register}
    (sameRegister : R = targetCtx.register) (decision : DecidableEq (Store targetCtx × H))
    (state : ExecutionState C (R.prod Reference)) (update : C → Store targetCtx × H)
    (returned : Store targetCtx × H)
    (positive : 0 < ((Eq.mp (congrArg
      (fun register : Register => ExecutionState (Store targetCtx × H)
        (register.prod Reference)) sameRegister)
      (@ExecutionState.mapClassical C (Store targetCtx × H) _ _ _ decision state update)).block
        returned).mass) :
    ∃ original, (update original).1 = returned.1 ∧ 0 < (state.block original).mass := by
  obtain ⟨original, same, live⟩ := mapped_live_source sameRegister decision state update
    returned positive
  exact ⟨original, congrArg Prod.fst same, live⟩

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width scalarWidth : Nat}

/-- Original validity supplies the fixed signed rows of this same actual returned Store. -/
lemma original_large_table_data
    (baseCount : Nat) (witness : Input.Witness width scalarWidth)
    (input : CInputRef ctx (Input.shape width scalarWidth))
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (validInput : ∀ entry, 0 < (state.block entry).mass →
      Input.valid witness (entry.1.read input))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (returned)
    (positive : 0 < (((SmallOrder.Preparation.code (model := model) baseCount input).execute
      environment Reference state).block returned).mass) :
    WindowTables.Outer.Preparation.Signed.Constants
        (SmallOrder.Preparation.tableFrame ctx width scalarWidth baseCount)
        witness.curve returned.1 ∧
      WindowTables.Outer.Preparation.Signed.pairedRows witness.curve
        (SmallOrder.Preparation.tableFrame ctx width scalarWidth baseCount)
        witness.instanceData.basePoint witness.instanceData.targetPoint returned.1 := by
  obtain ⟨step, equation, correct, _distribution⟩ :=
    SmallOrder.Preparation.code_large_sampleRecord (model := model)
      baseCount witness input environment large
  rw [equation Reference state validInput] at positive
  let update : (Store ctx × (model.HiddenState × History)) × CShape.Value (.bits scalarWidth) →
      Store (SmallOrder.Preparation.post ctx width scalarWidth baseCount) ×
        (model.HiddenState × (History ×
          (SmallOrder.Preparation.code (model := model) baseCount input).Path)) := fun entry =>
    let result := step (entry.1.1, entry.1.2.1) entry.2
    (result.1.1, (result.1.2, (entry.1.2.2, result.2)))
  obtain ⟨original, stores, originalPositive⟩ := mapped_live_store
    (C := (Store ctx × (model.HiddenState × History)) × CShape.Value (.bits scalarWidth))
    (H := model.HiddenState × (History ×
      (SmallOrder.Preparation.code (model := model) baseCount input).Path))
    (targetCtx := SmallOrder.Preparation.post ctx width scalarWidth baseCount)
    (R := ctx.register) (Reference := Reference)
    (SmallOrder.Preparation.post_register ctx width scalarWidth baseCount).symm
    _ (kernelChoice state (fun _ => BitWord.Random.uniformBits scalarWidth))
    update returned positive
  have live := kernelChoice_source_mass_pos state (fun _ => BitWord.Random.uniformBits scalarWidth)
    original.1 original.2 originalPositive
  have actual := correct (original.1.1, original.1.2.1) original.2
    (validInput original.1 live)
  exact ⟨stores ▸ actual.1, stores ▸ actual.2.1⟩

/-- The same actual sampled record supplies its legal full-width scalar and raw offset. -/
lemma original_large_offset_data
    (baseCount : Nat) (witness : Input.Witness width scalarWidth)
    (input : CInputRef ctx (Input.shape width scalarWidth))
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (validInput : ∀ entry, 0 < (state.block entry).mass →
      Input.valid witness (entry.1.read input))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (returned)
    (positive : 0 < (((SmallOrder.Preparation.code (model := model) baseCount input).execute
      environment Reference state).block returned).mass) :
    ∃ scalar : Nat, 1 ≤ scalar ∧ scalar < witness.instanceData.subgroupOrder ∧
      scalar < 2 ^ scalarWidth ∧
      returned.1.read (SmallOrder.Preparation.offsetRead ctx width scalarWidth baseCount) =
        OffsetPoint.Runtime.Preparation.rawOffset witness scalar := by
  obtain ⟨step, equation, correct, _distribution⟩ :=
    SmallOrder.Preparation.code_large_sampleRecord (model := model)
      baseCount witness input environment large
  rw [equation Reference state validInput] at positive
  let update : (Store ctx × (model.HiddenState × History)) × CShape.Value (.bits scalarWidth) →
      Store (SmallOrder.Preparation.post ctx width scalarWidth baseCount) ×
        (model.HiddenState × (History ×
          (SmallOrder.Preparation.code (model := model) baseCount input).Path)) := fun entry =>
    let result := step (entry.1.1, entry.1.2.1) entry.2
    (result.1.1, (result.1.2, (entry.1.2.2, result.2)))
  obtain ⟨original, stores, originalPositive⟩ := mapped_live_store
    (C := (Store ctx × (model.HiddenState × History)) × CShape.Value (.bits scalarWidth))
    (H := model.HiddenState × (History ×
      (SmallOrder.Preparation.code (model := model) baseCount input).Path))
    (targetCtx := SmallOrder.Preparation.post ctx width scalarWidth baseCount)
    (R := ctx.register) (Reference := Reference)
    (SmallOrder.Preparation.post_register ctx width scalarWidth baseCount).symm
    _ (kernelChoice state (fun _ => BitWord.Random.uniformBits scalarWidth))
    update returned positive
  have live := kernelChoice_source_mass_pos state (fun _ => BitWord.Random.uniformBits scalarWidth)
    original.1 original.2 originalPositive
  have actual := correct (original.1.1, original.1.2.1) original.2
    (validInput original.1 live)
  rcases actual with ⟨_constants, _rows, offset, lower, upper, fitted, _nonzero, rest⟩
  let scalar := OffsetSampler.Native.offsetNat witness.instanceData.subgroupOrder
    (BitWord.Random.sampleEquiv scalarWidth original.2).val
  refine ⟨scalar, lower, upper, fitted, ?_⟩
  exact (congrArg (fun store : Store
    (SmallOrder.Preparation.post ctx width scalarWidth baseCount) =>
      store.read (SmallOrder.Preparation.offsetRead ctx width scalarWidth baseCount))
    stores).symm.trans offset

lemma transported_table_metadata {kind : ProblemKind} {outer inner : RuntimeCtx kind}
    {fieldWidth rowBase : Nat}
    (frame : WindowTables.Outer.Frame outer fieldWidth (2 * (rowBase + 1)))
    (curve : CurveSpec fieldWidth) (lift : Transport outer inner)
    (before : Store outer) (after : Store inner) (reads : lift.ReadsAs before after)
    (first second : AffinePoint curve.curve)
    (constants : WindowTables.Outer.Preparation.Signed.Constants frame curve before)
    (rows : WindowTables.Outer.Preparation.Signed.pairedRows curve frame first second before) :
    WindowTables.Outer.Preparation.Signed.Constants (frame.transport lift) curve after ∧
      WindowTables.Outer.Preparation.Signed.pairedRows curve (frame.transport lift)
        first second after := by
  refine ⟨?_, ?_⟩
  · constructor
    · exact (reads (ClassicalRoutines.Modular.NativePower.wordRead frame.modulus)).trans
        constants.modulus
    · exact (congrArg CShape.Value.toNat
        (reads (.storage frame.zero.toCStorageRef))).trans constants.zero
    · exact (congrArg CShape.Value.toNat
        (reads (.storage frame.one.toCStorageRef))).trans constants.one
    · exact (congrArg (fun value : CShape.Value (.unsignedWord fieldWidth) =>
        (value.toNat : ZMod curve.field.modulus))
        (reads (.storage frame.curveA.toCStorageRef))).trans constants.curveA
  · constructor
    · intro index
      change CoordinateValue curve
        (after.read (lift.liftInput (WindowTables.rowRead frame.coordinates.x
          (WindowTables.firstBaseRows index))))
        (after.read (lift.liftInput (WindowTables.rowRead frame.coordinates.y
          (WindowTables.firstBaseRows index)))) _
      rw [reads, reads]
      exact rows.1 index
    · intro index
      change CoordinateValue curve
        (after.read (lift.liftInput (WindowTables.rowRead frame.coordinates.x
          (WindowTables.secondBaseRows index))))
        (after.read (lift.liftInput (WindowTables.rowRead frame.coordinates.y
          (WindowTables.secondBaseRows index)))) _
      rw [reads, reads]
      exact rows.2 index


/-- The original generator order makes every in-range positive actual scalar nonidentity. -/
lemma original_offset_nonzero_of_range (witness : Input.Witness width scalarWidth)
    (scalar : Nat) (lower : 1 ≤ scalar) (upper : scalar < witness.instanceData.subgroupOrder) :
    scalar • witness.instanceData.basePoint.toMathlib ≠ 0 :=
  nsmul_ne_zero_of_lt_addOrderOf (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one lower))
    (upper.trans_eq (OffsetPoint.Runtime.witness_base_order witness).symm)

end
end Point.Window.Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
