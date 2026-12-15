/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Source.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Payload
import all QuantumAlg.Components.Encoded.BitGates.Word.ConstantXor.Action
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Scope.Runtime
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Runtime.Preservation
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Storage.Scope
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Digit

/-! # Preservation of stored table columns and the target word of an ordinary query -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse.Sequence
noncomputable section
open Execution ClassicalWorkspace EncodedBit BinaryLabelEncoding
open EncodedBit.WindowLookup

/-- Every full original table column survives each actual query record. -/
lemma allocatedInputs_record_column {services : ClassicalOracleModel}
    {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} (within : Arithmetic.Sparse.width params ≤ capacity)
    (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (stream : Fin 2) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
      (2 ^ (highRemaining + lowWidth + 1)))
    (feedback : Sampling.Storage.Frame ctx capacity capacity (2 ^ lowWidth))
    (occurrence : Fin 6) (column : Fin 5) (store : Store ctx)
    (outcome : (allocatedInputs same stream bounded fits table feedback).Outcome
      (services := services) occurrence) :
    ((allocatedInputs same stream bounded fits table feedback).record params within
      occurrence store outcome).1.read (.storage (table.finishColumns column).toCStorageRef) =
      store.read (.storage (table.finishColumns column).toCStorageRef) := by
  let input := allocatedInputs same stream bounded fits table feedback
  exact table.unlookupRecord_read_column (input.parameters occurrence).frame
    (input.parameters occurrence).physical (input.parameters occurrence).sameWires
    input.output input.mask input.parity input.temporary
    (QueryColumns.column occurrence) column store outcome

/-- The second query reads the same five canonical arrays in the first query's actual Store. -/
lemma allocatedInputs_record_tableValue {services : ClassicalOracleModel}
    {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} (within : Arithmetic.Sparse.width params ≤ capacity)
    (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (stream : Fin 2) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
      (2 ^ (highRemaining + lowWidth + 1)))
    (feedback : Sampling.Storage.Frame ctx capacity capacity (2 ^ lowWidth))
    (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec capacity)
    (point : ClassicalAlgorithms.EllipticCurve.Point curve) (store : Store ctx)
    (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
      curve table point store)
    (outcome : (allocatedInputs same stream bounded fits table feedback).Outcome
      (services := services) 0) :
    ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue curve table point
      ((allocatedInputs same stream bounded fits table feedback).record params within
        0 store outcome).1 := by
  intro row column
  have retained := allocatedInputs_record_column within same stream bounded fits
    table feedback 0 column store outcome
  exact (congrArg (fun value : CShape.Value
    (.fixedVector (2 ^ (highRemaining + lowWidth + 1)) (.unsignedWord capacity)) =>
      value.get row) retained).trans (values row column)

private lemma fullWord_digit_ne (capacity : Nat) (port : WordPort) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (bit : Fin capacity) (digit : Fin (width + 1)) :
    ((resultWord (Nat.le_refl capacity) port).bit bit).wire ≠
      (digitBit capacity stream width bounded digit).wire := by
  refine Fin.cases ?_ (fun address => ?_) digit
  · exact resultWord_stream (Nat.le_refl capacity) port bit stream
  · exact resultWord_address (Nat.le_refl capacity) port bit _

private lemma enable_fullWord_flip (capacity : Nat) (port : WordPort) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (bit : Fin capacity) (state : Raw capacity) :
    Enable.step capacity stream width bounded
        (((resultWord (Nat.le_refl capacity) port).bit bit).flip state) =
      ((resultWord (Nat.le_refl capacity) port).bit bit).flip
        (Enable.step capacity stream width bounded state) := by
  have retained (digit : Fin (width + 1)) := get_flip_of_wire_ne
    ((resultWord (Nat.le_refl capacity) port).bit bit)
    (digitBit capacity stream width bounded digit)
    (fullWord_digit_ne capacity port stream width bounded bit digit) state
  change (if ∀ digit, (digitBit capacity stream width bounded digit).get
      (((resultWord (Nat.le_refl capacity) port).bit bit).flip state) = false then _ else _) =
    ((resultWord (Nat.le_refl capacity) port).bit bit).flip
      (if ∀ digit, (digitBit capacity stream width bounded digit).get state = false then state
        else (Enable.outputBit capacity).flip state)
  simp only [retained]
  split_ifs
  · rfl
  · exact flip_comm (Enable.outputBit capacity)
      ((resultWord (Nat.le_refl capacity) port).bit bit) state

private lemma enable_fullWord_set (capacity : Nat) (port : WordPort) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (value : Fin (2 ^ capacity))
    (state : Raw capacity) :
    Enable.step capacity stream width bounded
        (resultSetConstant (resultWord (Nat.le_refl capacity) port) value state) =
      resultSetConstant (resultWord (Nat.le_refl capacity) port) value
        (Enable.step capacity stream width bounded state) := by
  have retained (bit : Fin capacity) := Enable.step_other capacity stream width bounded
    ((resultWord (Nat.le_refl capacity) port).bit bit)
    (resultWord_pool (Nat.le_refl capacity) port bit ⟨1, by decide⟩).symm state
  unfold resultSetConstant
  simp only [retained]
  exact Word.action_xorConstantStep_comm (Enable.step capacity stream width bounded)
    (resultWord (Nat.le_refl capacity) port) _
    (enable_fullWord_flip capacity port stream width bounded) state

private def payloadPrefix (capacity : Nat) : WordPort →
    EncodedBit.Word (MAU.Inversion.SharedEEA.Scanned.OutputCopy.encoding capacity) capacity
  | .work1 => ⟨fun index => prodLeftBit (MAU.Inversion.SharedEEA.Scanned.encoding capacity)
      (.finIdentity capacity) (MAU.Inversion.SharedEEA.Scanned.sourceBit capacity
        (MAU.Inversion.SharedEEA.firstWordBit capacity ⟨index.val, by omega⟩))⟩
  | .work2 => ⟨fun index => prodLeftBit (MAU.Inversion.SharedEEA.Scanned.encoding capacity)
      (.finIdentity capacity) (MAU.Inversion.SharedEEA.Scanned.sourceBit capacity
        (MAU.Inversion.SharedEEA.secondWordBit capacity ⟨index.val, by omega⟩))⟩
  | .numerator => ⟨fun index => prodRightBit
      (MAU.Inversion.SharedEEA.Scanned.encoding capacity) (.finIdentity capacity)
      (BinaryLabelEncoding.finIdentityBit capacity (WireAddress.littleEndianWire index))⟩

private lemma fullWord_prefix_set (capacity : Nat) (port : WordPort)
    (value : Fin (2 ^ capacity)) (state : Frame.Raw capacity) :
    resultSetConstant (Source.Word.fullTarget capacity port) value state =
      (resultSetConstant (payloadPrefix capacity port) value state.1, state.2) := by
  have word : Source.Word.fullTarget capacity port =
      Word.onProductLeft Frame.controlsEncoding (payloadPrefix capacity port) := by
    cases port <;> rfl
  exact (congrArg (fun target : EncodedBit.Word (Frame.encoding capacity) capacity =>
    resultSetConstant target value state) word).trans
    (Word.resultSetConstant_onProductLeft Frame.controlsEncoding (payloadPrefix capacity port)
      value state.1 state.2)

private lemma fullWord_window_prefix_set (capacity : Nat) (port : WordPort)
    (value : Fin (2 ^ capacity)) (state : Raw capacity) :
    resultSetConstant (resultWord (Nat.le_refl capacity) port) value state =
      ((resultSetConstant (payloadPrefix capacity port) value state.1.1, state.1.2), state.2) :=
  (Inversion.Normal.Readout.window_setWord port value state.1 state.2).trans
    (congrArg (fun point : Frame.Raw capacity => (point, state.2))
      (fullWord_prefix_set capacity port value state.1))

private lemma stream_fullWord_set (capacity : Nat) (port : WordPort) (stream : Fin 2)
    (value : Fin (2 ^ capacity)) (state : Raw capacity) :
    (streamPlacement capacity stream).grouping
        (resultSetConstant (resultWord (Nat.le_refl capacity) port) value state) =
      resultSetConstant (resultWord (Nat.le_refl capacity) port) value
        ((streamPlacement capacity stream).grouping state) := by
  have middle : (streamPlacement capacity stream).grouping
      ((resultSetConstant (payloadPrefix capacity port) value state.1.1, state.1.2), state.2) =
        ((resultSetConstant (payloadPrefix capacity port) value
          ((streamPlacement capacity stream).grouping state).1.1,
          ((streamPlacement capacity stream).grouping state).1.2),
          ((streamPlacement capacity stream).grouping state).2) := by
    rw [streamPlacement_grouping, streamPlacement_grouping]
    split_ifs <;> rfl
  exact (congrArg (streamPlacement capacity stream).grouping
    (fullWord_window_prefix_set capacity port value state)).trans
      (middle.trans (fullWord_window_prefix_set capacity port value _).symm)

private def preparedPoint {capacity : Nat} (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (state : Raw capacity) : Frame.Raw capacity :=
  ((streamPlacement capacity stream).grouping
    (Enable.step capacity stream width bounded state)).1

private lemma selected_fullWord_set (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (occurrence : Fin 6)
    (ordinary : occurrence.val ≠ 3) (state : Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get state.1 = false)
    (sourceCanonical : let grouped := (Placement.layout within
      (QueryColumns.assignment occurrence)).grouping state.1
      (enable params within (QueryColumns.assignment occurrence)).get grouped.2 = true →
        Arithmetic.Sparse.Canonical params grouped.1.1.1.1)
    (targetCanonical : let grouped := (Placement.layout within
      (QueryColumns.assignment occurrence)).grouping state.1
      (enable params within (QueryColumns.assignment occurrence)).get grouped.2 = true →
        Arithmetic.Sparse.Canonical params grouped.1.1.1.2) :
    let ports := QueryColumns.assignment occurrence
    let value := ports.target.value (ordinaryStep params within ports state.1)
    (selectedStep params within occurrence state.1, state.2) =
      resultSetConstant (resultWord (Nat.le_refl capacity) ports.target) value state := by
  intro ports value
  have point := Source.Word.ordinary_full_setter params within ports state.1
    clean sourceCanonical targetCanonical
  have selected : selectedStep params within occurrence state.1 =
      ordinaryStep params within ports state.1 := by
    have choice : (if occurrence.val = 3 then exceptionalStep params within ports
        else ordinaryStep params within ports) =
          (ordinaryStep params within ports : Frame.Raw capacity → Frame.Raw capacity) :=
      ite_eq_right ordinary
    exact congrFun choice state.1
  exact (congrArg (fun point : Frame.Raw capacity => (point, state.2))
    (selected.trans point)).trans
      (Inversion.Normal.Readout.window_setWord ports.target value state.1 state.2).symm

private lemma placed_set_of_grouped (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2) (occurrence : Fin 6)
    (state : Raw capacity) (value : Fin (2 ^ capacity))
    (column :
      let grouped := (streamPlacement capacity stream).grouping state
      (selectedStep params within occurrence grouped.1, grouped.2) =
        resultSetConstant
          (resultWord (Nat.le_refl capacity) (QueryColumns.assignment occurrence).target)
          value grouped) :
    placedStep params within stream occurrence state =
      resultSetConstant
        (resultWord (Nat.le_refl capacity) (QueryColumns.assignment occurrence).target)
        value state := by
  let grouping := (streamPlacement capacity stream).grouping
  let grouped := grouping state
  let port := (QueryColumns.assignment occurrence).target
  let setTarget : Raw capacity → Raw capacity :=
    resultSetConstant (resultWord (Nat.le_refl capacity) port) value
  have restored : grouping.symm (selectedStep params within occurrence grouped.1, grouped.2) =
      grouping.symm (setTarget grouped) := congrArg grouping.symm column
  have transported : grouping.symm (setTarget grouped) = setTarget state :=
    (Equiv.symm_apply_eq grouping).mpr (stream_fullWord_set capacity port stream value state).symm
  have original : placedStep params within stream occurrence state =
      grouping.symm (selectedStep params within occurrence grouped.1, grouped.2) := rfl
  exact original.trans (restored.trans transported)

private lemma body_fullWord_set (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (state : Raw capacity)
    (clean : ∀ index : Fin 3,
      (arithmeticFlag capacity index).get (preparedPoint stream width bounded state) = false)
    (sourceCanonical : let grouped := (Placement.layout within
      (QueryColumns.assignment occurrence)).grouping (preparedPoint stream width bounded state)
      (enable params within (QueryColumns.assignment occurrence)).get grouped.2 = true →
        Arithmetic.Sparse.Canonical params grouped.1.1.1.1)
    (targetCanonical : let grouped := (Placement.layout within
      (QueryColumns.assignment occurrence)).grouping (preparedPoint stream width bounded state)
      (enable params within (QueryColumns.assignment occurrence)).get grouped.2 = true →
        Arithmetic.Sparse.Canonical params grouped.1.1.1.2) :
    bodyStep params within stream width bounded occurrence state =
      resultSetConstant (resultWord (Nat.le_refl capacity)
        (QueryColumns.assignment occurrence).target)
        ((QueryColumns.assignment occurrence).target.value
          (ordinaryStep params within (QueryColumns.assignment occurrence)
            (preparedPoint stream width bounded state))) state := by
  let enabled : Raw capacity := Enable.step capacity stream width bounded state
  let grouped := (streamPlacement capacity stream).grouping enabled
  let ports := QueryColumns.assignment occurrence
  let value := ports.target.value (ordinaryStep params within ports grouped.1)
  let setTarget : Raw capacity → Raw capacity :=
    resultSetConstant (resultWord (Nat.le_refl capacity) ports.target) value
  let toggle : Raw capacity → Raw capacity := Enable.step capacity stream width bounded
  have column := selected_fullWord_set params within occurrence ordinary grouped clean
    sourceCanonical targetCanonical
  have placed := placed_set_of_grouped params within stream occurrence enabled value column
  have toggled : toggle (placedStep params within stream occurrence enabled) =
      toggle (setTarget enabled) := congrArg toggle placed
  have commute : toggle (setTarget enabled) = setTarget (toggle enabled) :=
    enable_fullWord_set capacity ports.target stream width bounded value enabled
  have disabled : toggle enabled = state := Enable.step_step capacity stream width bounded state
  have originalBody : bodyStep params within stream width bounded occurrence state =
      toggle (placedStep params within stream occurrence enabled) := rfl
  exact originalBody.trans (toggled.trans (commute.trans (congrArg setTarget disabled)))


end
end Point.Window.Query.Sparse.Sequence
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
