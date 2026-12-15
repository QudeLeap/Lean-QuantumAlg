/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Coordinates.Resources.Events
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Sub.Resources
import all QuantumAlg.Core.Execution.Circuit.Weighted

/-!
# Independent native resources of runtime signed preparation

The allowance depends only on public word width and finite family count. It
contains the actual p/a copies, increment, point unpacks, shared subtraction
and every native operation of both complete base families. The serial duration
bound uses the same event allowance with arbitrary nonnegative native durations.
Neither code nor allowance receives a field specification or an input value.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime

open Execution ClassicalWorkspace Modular.NativePower
open scoped BigOperators

noncomputable section

/-- Independent native allowances in the actual fifteen-slot runtime doubling order. -/
def doubleSlotEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width length : Nat) : Fin 15 → ResourcePool model :=
  let add := ResourcePool.ofList (Field.Native.Shared.addTrace model width)
  let sub := ResourcePool.ofList (Field.Native.Shared.subTrace model width)
  let multiply := multiplyEnvelope model width
  let write := Accounting.rowWriteEnvelope model width length
  ![add, Field.Native.Shared.sharedCoefficientEnvelope model width, multiply, add, add, add,
    multiply, add, multiply, sub, sub, multiply, sub, write, write]

/-- All actual native slots of one runtime coordinate doubling. -/
def doubleEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width length : Nat) : ResourcePool model :=
  ∑ index, doubleSlotEnvelope model width length index

/-- Two real seed writes and sixteen runtime doublings for every subsequent base. -/
def basesEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width length baseCount : Nat) : ResourcePool model :=
  2 • Accounting.rowWriteEnvelope model width length +
    baseCount • (16 • doubleEnvelope model width length)

/-- Both disjoint families occupy the same actual pair of finite arrays. -/
def pairedEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width baseCount : Nat) : ResourcePool model :=
  basesEnvelope model width (2 * (baseCount + 1)) baseCount +
    basesEnvelope model width (2 * (baseCount + 1)) baseCount

/-- One original nominal point is unpacked by its actual width-indexed native instruction. -/
def unpackEnvelope (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    ResourcePool model :=
  ResourcePool.singleton (.classicalOperation (BitWord.selectedCoordinate (execution := model)
    (.nominalEncoding (.unpackEllipticCurvePoint width))))

/-- Both unpacks and the actual shared subtraction precede the complete two-family loops. -/
def scopeEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width baseCount : Nat) : ResourcePool model :=
  unpackEnvelope model width + (unpackEnvelope model width +
    (ResourcePool.ofList (Field.Native.Shared.subTrace model width) +
      pairedEnvelope model width baseCount))

/-- Two actual caller-word copies and the one-cell initialization are all paid. -/
def initializationEnvelope (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    ResourcePool model :=
  ResourcePool.ofList
    [.classicalOperation (BitWord.selectedCoordinate (execution := model)
        (.wordUnary .copy (width + 1))),
      .classicalOperation (BitWord.selectedCoordinate (execution := model)
          (.wordUnary .copy width)),
      ConstantWord.incrementEvent model width]

/-- The complete allowance is independent of all runtime input values and actual paths. -/
def envelope (model : ExecutionModel) [BitWord.Selected model]
    (width baseCount : Nat) : ResourcePool model :=
  initializationEnvelope model width + scopeEnvelope model width baseCount

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width length baseCount : Nat}

private lemma double_pool_le (frame : CoordinateFrame ctx width length)
    (source destination : Fin length)
    (path : (frame.runtimeDoubleCircuit (model := model) source destination).Path) :
    (frame.runtimeDoubleCircuit (model := model) source destination).resourcePool path ≤
      doubleEnvelope model width length := by
  unfold CoordinateFrame.runtimeDoubleCircuit doubleEnvelope
  apply Circuit.forRange_pool_le_sum
  intro index selected
  fin_cases index <;> first
    | exact (Field.Native.Shared.sharedAddIntoWord_resourcePool _ _ _ _ selected).le
    | exact Field.Native.Shared.sharedCoefficientIntoWord_pool_le _ _ _ selected
    | exact (nativePower_scopedMultiply_pool _ _ _ _ selected).le
    | exact (Field.Native.Shared.sharedSubIntoWord_resourcePool _ _ _ _ selected).le
    | exact (Accounting.rowWrite_pool _ _ _ selected).le

private lemma baseStep_pool_le (frame : CoordinateFrame ctx width length)
    (source destination : Fin length)
    (path : (frame.runtimeBaseStep (model := model) source destination).Path) :
    (frame.runtimeBaseStep (model := model) source destination).resourcePool path ≤
      16 • doubleEnvelope model width length := by
  have first := double_pool_le frame source destination path.1
  have rest := Accounting.range_pool_le 15
    (fun _ => frame.runtimeDoubleCircuit (model := model) destination destination)
    (doubleEnvelope model width length)
    (fun _ selected => double_pool_le frame destination destination selected) path.2
  have both := Accounting.seq_pool_le _ _ _ _ path first rest
  exact both.trans_eq (by rw [show 16 = 15 + 1 from rfl, add_nsmul, one_nsmul, add_comm])

private lemma bases_pool_le (frame : CoordinateFrame ctx width length)
    (sourceX sourceY : CInputRef ctx (.unsignedWord width))
    (rows : Fin (baseCount + 1) → Fin length)
    (path : (frame.runtimePrepareBasesAt (model := model) sourceX sourceY rows).Path) :
    (frame.runtimePrepareBasesAt (model := model) sourceX sourceY rows).resourcePool path ≤
      basesEnvelope model width length baseCount := by
  have seed := (frame.seedCircuit_pool sourceX sourceY (rows 0) path.1).le
  have rest := Accounting.range_pool_le baseCount
    (fun index => frame.runtimeBaseStep (model := model) (rows index.castSucc) (rows index.succ))
    (16 • doubleEnvelope model width length)
    (fun index selected => baseStep_pool_le frame (rows index.castSucc) (rows index.succ)
      selected) path.2
  exact Accounting.seq_pool_le _ _ _ _ path seed rest

private lemma paired_pool_le (frame : Frame ctx width (2 * (baseCount + 1)))
    (firstX firstY secondX secondY : CInputRef ctx (.unsignedWord width))
    (path : (pairedFamilies (model := model) frame firstX firstY secondX secondY).Path) :
    (pairedFamilies (model := model) frame firstX firstY secondX secondY).resourcePool path ≤
      pairedEnvelope model width baseCount :=
  Accounting.seq_pool_le _ _ _ _ path
    (bases_pool_le frame.coordinates firstX firstY (@firstBaseRows baseCount) path.1)
    (bases_pool_le frame.coordinates secondX secondY (@secondBaseRows baseCount) path.2)

private lemma unpack_pool (input : CInputRef ctx (PointShape width))
    (output : CWriteRef ctx (PointEquality.RawPointShape width))
    (path : (BitWord.instruction (execution := model)
      (.unpackEllipticCurvePoint width ctx input output)).Path) :
    (BitWord.instruction (execution := model)
      (.unpackEllipticCurvePoint width ctx input output)).resourcePool path =
        unpackEnvelope model width := by
  rw [Circuit.resourcePool, BitWord.bitWord_instruction_eventTrace]
  rfl

/-- Actual lexical allocation retains all native events and releases only the real scratch cells. -/
lemma scope_pool_le (frame : Frame ctx width (2 * (baseCount + 1)))
    (base target : CInputRef ctx (PointShape width))
    (path : (scope (model := model) frame base target).Path) :
    (scope (model := model) frame base target).resourcePool path ≤
      scopeEnvelope model width baseCount := by
  apply withCellsFrom_pool_le (Transport.id ctx) (scratchShapes width)
    (callbackBody frame base target) (scopeEnvelope model width baseCount) _ path
  intro inner cells distinct lift separated selected
  exact Accounting.seq_pool_le _ _ _ _ selected (unpack_pool _ _ selected.1).le
    (Accounting.seq_pool_le _ _ _ _ selected.2 (unpack_pool _ _ selected.2.1).le
      (Accounting.seq_pool_le _ _ _ _ selected.2.2
        (Field.Native.Shared.sharedSubIntoWord_resourcePool _ _ _ _ selected.2.2.1).le
        (paired_pool_le _ _ _ _ _ selected.2.2.2)))

/-- The same runtime p/a preparation obeys the complete independent native-event allowance. -/
lemma prepareFrom_pool_le (frame : Frame ctx width (2 * (baseCount + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (coefficient : CInputRef ctx (.unsignedWord width))
    (base target : CInputRef ctx (PointShape width))
    (path : (prepareFrom (model := model) frame modulus coefficient base target).Path) :
    (prepareFrom (model := model) frame modulus coefficient base target).resourcePool path ≤
      envelope model width baseCount := by
  have initialization :
      (frame.initializeFrom (model := model) modulus coefficient).resourcePool path.1 =
        initializationEnvelope model width := by
    rw [Circuit.resourcePool, frame.initializeFrom_eventTrace]
    rfl
  exact Accounting.seq_pool_le _ _ _ _ path initialization.le
    (scope_pool_le frame base target path.2)

/-- Arbitrary native durations are charged against this same independently defined event pool. -/
lemma prepareFrom_depth_le (frame : Frame ctx width (2 * (baseCount + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (coefficient : CInputRef ctx (.unsignedWord width))
    (base target : CInputRef ctx (PointShape width)) (duration : Resource.Event model → Nat)
    (path : (prepareFrom (model := model) frame modulus coefficient base target).Path) :
    (prepareFrom (model := model) frame modulus coefficient base target).depth duration path ≤
      ResourcePool.weightedCount duration (envelope model width baseCount) :=
  Circuit.depth_le_weightedCount_of_pool_le _ duration _ path
    (prepareFrom_pool_le frame modulus coefficient base target path)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime
