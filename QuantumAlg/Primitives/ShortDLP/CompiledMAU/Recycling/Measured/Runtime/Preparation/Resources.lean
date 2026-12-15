/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Reference
import all QuantumAlg.Core.Algorithm.ExecutionState.Unitary
import all QuantumAlg.Core.Base.Gate.BasisAction
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Classical.Workspace.Prefix
import all QuantumAlg.Core.Execution.Classical.Workspace.Prefix.Embedding
import all QuantumAlg.Core.Execution.Context.Embedding.Union
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Context.Permutation.References
import all QuantumAlg.Core.Execution.Context.Relabeling.References
import all QuantumAlg.Core.Execution.Context.Union.References
import all QuantumAlg.Core.Execution.Instrument.WorkspacePrefix
import all QuantumAlg.Core.Execution.Measurement.Cells.Bounds
import all QuantumAlg.Core.Execution.Measurement.Cells.Frame
import all QuantumAlg.Core.Execution.Preparation.Resources
import all QuantumAlg.Core.Execution.Trace.Bounds
import all QuantumAlg.Core.Execution.Trace.Composition
import all QuantumAlg.Core.Execution.Trace.Preparation
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Execution
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax.Storage.Finite
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Execution
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Record
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Construction
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation.Observation
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation.Seed
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.EncodedPower
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Execution
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Program
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Execution
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Record
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Stage.Components
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Stage.Tail

/-! # Actual runtime preparation resources -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation
noncomputable section
open scoped BigOperators
open Execution ClassicalWorkspace
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open NormalizedVector EncodedBit.MeasuredUncompute
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Exponentiation.Gidney.Measured.Runtime
attribute [local instance] Classical.decEq

/-- Both actual native instructions are present on every classical prefix path. -/
lemma seedClassical_count {ctx : RuntimeCtx .quantum} (width : Nat)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (seedClassical width modulus).Path) :
    ((seedClassical width modulus).eventTrace path).length = 2 := by
  change ((BitWord.instruction (execution := Model) (seedIncrement ctx width)).eventTrace path.1 ++
    (BitWord.instruction (execution := Model) (seedEqual width modulus)).eventTrace
      path.2).length = 2
  rw [BitWord.bitWord_instruction_eventTrace, BitWord.bitWord_instruction_eventTrace]
  rfl

/-- Stored syntax includes both paid prefix leaves and their sequence node. -/
lemma seedClassical_size {ctx : RuntimeCtx .quantum} (width : Nat)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    (seedClassical width modulus).size = 3 := rfl

/-- A real native source flip stores precisely its one original leaf. -/
lemma seedSource_size (w : Nat) : (seedSource (w + 1)).size = 1 := rfl

/-- Both fixed bit arms remain stored, even when the actual modulus selects identity. -/
lemma seedSelect_size {ctx : RuntimeCtx .quantum} (w : Nat)
    (sameWires : (Physical.qubits (w + 1)).toQuantum.wires = ctx.quantumLayout.wires) :
    (seedSelect (w + 1) sameWires).size = 6 := rfl

lemma seedProgram_size {ctx : RuntimeCtx .quantum} (w : Nat)
    (sameWires : (Physical.qubits (w + 1)).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (w + 2))) :
    (seedProgram (w + 1) sameWires modulus).size = 12 := by
  have selected := seedSelect_size w sameWires
  have paid := seedClassical_size (w + 1) modulus
  change 1 + (1 + (1 + _ + _)) = 12
  rw [paid, selected]

lemma seedProgram_zero_size {ctx : RuntimeCtx .quantum}
    (sameWires : (Physical.qubits 0).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord 1)) :
    (seedProgram 0 sameWires modulus).size = 1 := rfl

/-- Both paid classical writes have zero quantum time and retain their charged native events. -/
lemma seedClassical_time {ctx : RuntimeCtx .quantum} (width : Nat)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (seedClassical width modulus).Path) :
    (seedClassical width modulus).quantumTime path = 0 := by
  rfl

lemma seedProgram_zero_trace {ctx : RuntimeCtx .quantum}
    (sameWires : (Physical.qubits 0).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord 1)) (path : (seedProgram 0 sameWires modulus).Path) :
    (seedProgram 0 sameWires modulus).eventTrace path = [] := rfl

/-- The paid body keeps exactly its actual two-cell context resident throughout. -/
lemma seedBody_resident {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (seedBody width sameWires modulus).Path) :
    (seedBody width sameWires modulus).peakResidentSpace path =
      (SeedCtx ctx width).residentSpace := by
  have outer := Circuit.peakResidentSpace_seq
    (seedClassical width modulus) (seedSelect width sameWires) path
  have inner := Circuit.peakResidentSpace_seq
    (BitWord.instruction (execution := Model) (seedIncrement ctx width))
    (BitWord.instruction (execution := Model) (seedEqual width modulus)) path.1
  have selected : (seedSelect width sameWires).peakResidentSpace path.2 =
      (SeedCtx ctx width).residentSpace := by
    rcases path.2 with unchanged | flipped <;> exact SpacePool.max_zero _
  have increment :
      (BitWord.instruction (execution := Model) (seedIncrement ctx width)).peakResidentSpace
        path.1.1 = (SeedCtx ctx width).residentSpace := SpacePool.max_zero _
  have compared :
      (BitWord.instruction (execution := Model) (seedEqual width modulus)).peakResidentSpace
        path.1.2 = (SeedCtx ctx width).residentSpace := SpacePool.max_zero _
  have first := (inner.trans (congrArg₂ SpacePool.max increment compared)).trans
    (SpacePool.max_self _)
  have complete := outer.trans (congrArg₂ SpacePool.max first selected)
  exact complete.trans (SpacePool.max_self _)

/-- Actual native writes and either selected unitary keep exactly the live auxiliary context. -/
lemma seedBody_auxiliary {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (seedBody width sameWires modulus).Path) :
    (seedBody width sameWires modulus).peakAuxiliarySpace path =
      (SeedCtx ctx width).auxiliarySpace := by
  have outer := Circuit.peakAuxiliarySpace_seq
    (seedClassical width modulus) (seedSelect width sameWires) path
  have inner := Circuit.peakAuxiliarySpace_seq
    (BitWord.instruction (execution := Model) (seedIncrement ctx width))
    (BitWord.instruction (execution := Model) (seedEqual width modulus)) path.1
  have selected : (seedSelect width sameWires).peakAuxiliarySpace path.2 =
      (SeedCtx ctx width).auxiliarySpace := by
    rcases path.2 with unchanged | flipped <;> exact SpacePool.max_zero _
  have increment :
      (BitWord.instruction (execution := Model) (seedIncrement ctx width)).peakAuxiliarySpace
        path.1.1 = (SeedCtx ctx width).auxiliarySpace := SpacePool.max_zero _
  have compared :
      (BitWord.instruction (execution := Model) (seedEqual width modulus)).peakAuxiliarySpace
        path.1.2 = (SeedCtx ctx width).auxiliarySpace := SpacePool.max_zero _
  have first := (inner.trans (congrArg₂ SpacePool.max increment compared)).trans
    (SpacePool.max_self _)
  have complete := outer.trans (congrArg₂ SpacePool.max first selected)
  exact complete.trans (SpacePool.max_self _)

/-- Both scopes charge the same live word and bit together on every actual path. -/
lemma seedScopes_resident {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (seedScopes width sameWires modulus).Path) :
    (seedScopes width sameWires modulus).peakResidentSpace path =
      (SeedCtx ctx width).residentSpace := by
  let nested := Circuit.workspace (model := Model) (SeedOneCtx ctx width)
    (SeedOneCtx ctx width).canonicalFreshKey .bit
    (SeedOneCtx ctx width).canonicalFreshKey_fresh (seedBody width sameWires modulus)
  have outer := Circuit.peakResidentSpace_workspace ctx.canonicalFreshKey
    (.unsignedWord (width + 1)) ctx.canonicalFreshKey_fresh nested path
  have inner := Circuit.peakResidentSpace_workspace (SeedOneCtx ctx width).canonicalFreshKey
    .bit (SeedOneCtx ctx width).canonicalFreshKey_fresh (seedBody width sameWires modulus) path
  have paid := seedBody_resident width sameWires modulus path
  have traced := outer.trans (congrArg (SpacePool.max ctx.residentSpace)
    (inner.trans (congrArg (SpacePool.max (SeedOneCtx ctx width).residentSpace) paid)))
  have collapsed : SpacePool.max ctx.residentSpace
      (SpacePool.max (SeedOneCtx ctx width).residentSpace (SeedCtx ctx width).residentSpace) =
      (SeedCtx ctx width).residentSpace := by
    change SpacePool.max ctx.residentSpace
      (SpacePool.max (SpacePool.ofShape (.unsignedWord (width + 1)) + ctx.residentSpace)
        (SpacePool.ofShape .bit +
          (SpacePool.ofShape (.unsignedWord (width + 1)) + ctx.residentSpace))) =
      SpacePool.ofShape .bit +
        (SpacePool.ofShape (.unsignedWord (width + 1)) + ctx.residentSpace)
    ext axis
    change max (ctx.residentSpace axis)
      (max ((SpacePool.ofShape (.unsignedWord (width + 1))) axis + ctx.residentSpace axis)
        ((SpacePool.ofShape .bit) axis +
          ((SpacePool.ofShape (.unsignedWord (width + 1))) axis + ctx.residentSpace axis))) =
      (SpacePool.ofShape .bit) axis +
        ((SpacePool.ofShape (.unsignedWord (width + 1))) axis + ctx.residentSpace axis)
    omega
  exact traced.trans collapsed

/-- Both scopes charge the same live word and bit together on every actual path. -/
lemma seedScopes_auxiliary {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (seedScopes width sameWires modulus).Path) :
    (seedScopes width sameWires modulus).peakAuxiliarySpace path =
      (SeedCtx ctx width).auxiliarySpace := by
  let nested := Circuit.workspace (model := Model) (SeedOneCtx ctx width)
    (SeedOneCtx ctx width).canonicalFreshKey .bit
    (SeedOneCtx ctx width).canonicalFreshKey_fresh (seedBody width sameWires modulus)
  have outer := Circuit.peakAuxiliarySpace_workspace ctx.canonicalFreshKey
    (.unsignedWord (width + 1)) ctx.canonicalFreshKey_fresh nested path
  have inner := Circuit.peakAuxiliarySpace_workspace (SeedOneCtx ctx width).canonicalFreshKey
    .bit (SeedOneCtx ctx width).canonicalFreshKey_fresh (seedBody width sameWires modulus) path
  have paid := seedBody_auxiliary width sameWires modulus path
  have traced := outer.trans (congrArg (SpacePool.max ctx.auxiliarySpace)
    (inner.trans (congrArg (SpacePool.max (SeedOneCtx ctx width).auxiliarySpace) paid)))
  have collapsed : SpacePool.max ctx.auxiliarySpace
      (SpacePool.max (SeedOneCtx ctx width).auxiliarySpace (SeedCtx ctx width).auxiliarySpace) =
      (SeedCtx ctx width).auxiliarySpace := by
    change SpacePool.max ctx.auxiliarySpace
      (SpacePool.max (SpacePool.ofShape (.unsignedWord (width + 1)) + ctx.auxiliarySpace)
        (SpacePool.ofShape .bit +
          (SpacePool.ofShape (.unsignedWord (width + 1)) + ctx.auxiliarySpace))) =
      SpacePool.ofShape .bit +
        (SpacePool.ofShape (.unsignedWord (width + 1)) + ctx.auxiliarySpace)
    ext axis
    change max (ctx.auxiliarySpace axis)
      (max ((SpacePool.ofShape (.unsignedWord (width + 1))) axis + ctx.auxiliarySpace axis)
        ((SpacePool.ofShape .bit) axis +
          ((SpacePool.ofShape (.unsignedWord (width + 1))) axis + ctx.auxiliarySpace axis))) =
      (SpacePool.ofShape .bit) axis +
        ((SpacePool.ofShape (.unsignedWord (width + 1))) axis + ctx.auxiliarySpace axis)
    omega
  exact traced.trans collapsed

/-- The actual selected seed arm has at most one native quantum gate. -/
lemma seedSelect_time {ctx : RuntimeCtx .quantum} (w : Nat)
    (sameWires : (Physical.qubits (w + 1)).toQuantum.wires = ctx.quantumLayout.wires)
    (path : (seedSelect (w + 1) sameWires).Path) :
    (seedSelect (w + 1) sameWires).quantumTime path ≤ 1 := by
  rcases path with unchanged | flipped
  · exact Nat.zero_le _
  · exact Nat.le_refl _

/-- Both real paid classical leaves remain before the single selected quantum gate. -/
lemma seedScopes_time {ctx : RuntimeCtx .quantum} (w : Nat)
    (sameWires : (Physical.qubits (w + 1)).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (w + 2)))
    (path : (seedScopes (w + 1) sameWires modulus).Path) :
    (seedScopes (w + 1) sameWires modulus).quantumTime path ≤ 1 := by
  have paid := seedClassical_time (w + 1) modulus path.1
  have selected := seedSelect_time w sameWires path.2
  have composed := Circuit.quantumTime_seq (seedClassical (w + 1) modulus)
    (seedSelect (w + 1) sameWires) path.1 path.2
  have reduced := composed.trans (congrArg
    (fun value : Nat => value + (seedSelect (w + 1) sameWires).quantumTime path.2) paid)
  exact reduced.le.trans (by simpa only [Nat.zero_add] using selected)

/-- Width zero skips loading; every positive width retains the same paid loader bound. -/
lemma seedProgram_time {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (seedProgram width sameWires modulus).Path) :
    (seedProgram width sameWires modulus).quantumTime path ≤ 1 := by
  cases width with
  | zero => exact Nat.zero_le _
  | succ w => exact seedScopes_time w sameWires modulus path

/-- The loader charges zero scratch at width zero and both actual cells otherwise. -/
lemma seedProgram_resident {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (seedProgram width sameWires modulus).Path) :
    (seedProgram width sameWires modulus).peakResidentSpace path =
      if width = 0 then ctx.residentSpace else
        SpacePool.ofShape .bit +
          (SpacePool.ofShape (.unsignedWord (width + 1)) + ctx.residentSpace) := by
  cases width with
  | zero => exact SpacePool.max_zero _
  | succ w => exact seedScopes_resident (w + 1) sameWires modulus path

/-- The loader charges zero scratch at width zero and both actual cells otherwise. -/
lemma seedProgram_auxiliary {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (seedProgram width sameWires modulus).Path) :
    (seedProgram width sameWires modulus).peakAuxiliarySpace path =
      if width = 0 then ctx.auxiliarySpace else
        SpacePool.ofShape .bit +
          (SpacePool.ofShape (.unsignedWord (width + 1)) + ctx.auxiliarySpace) := by
  cases width with
  | zero => exact SpacePool.max_zero _
  | succ w => exact seedScopes_auxiliary (w + 1) sameWires modulus path

/-- Every actual retain and its sequence node remain present in stored syntax. -/
lemma allocate_size {model : ExecutionModel} (ctx : RuntimeCtx model.kind)
    (dimension : ℕ+) (count : Nat) :
    (MeasurementCells.allocate (model := model) ctx dimension count).size = 2 * count + 1 := by
  induction count with
  | zero => rfl
  | succ count ih =>
      change 1 + _ + 1 = _
      rw [ih]
      omega

lemma runtimeAllocate_size (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell width : Nat) :
    (runtimeAllocate caller noQuantum m ell width).size =
      2 * (resultBits m ell + (width - 2)) + 3 := by
  have cells := allocate_size (model := Model) (bankContext caller noQuantum width) 2
    (resultBits m ell + (width - 2))
  calc
    _ = 1 + 1 + (MeasurementCells.allocate (model := Model)
        (bankContext caller noQuantum width) 2 (resultBits m ell + (width - 2))).size := rfl
    _ = _ := by omega

/-- Width zero skips only loading, retaining the original allocation and its syntax. -/
lemma runtimePrepare_size (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell width : Nat)
    (modulus : CInputRef caller (.unsignedWord (width + 1))) :
    (runtimePrepare caller noQuantum m ell width modulus).size =
      2 * (resultBits m ell + (width - 2)) + if width = 0 then 5 else 16 := by
  have allocated := runtimeAllocate_size caller noQuantum m ell width
  change 1 + _ + _ = _
  rw [allocated]
  cases width with
  | zero =>
      rw [seedProgram_zero_size]
      simp only [ite_true]
      omega
  | succ width =>
      rw [seedProgram_size]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      omega

lemma runtimeAllocate_time (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell width : Nat)
    (path : (runtimeAllocate caller noQuantum m ell width).Path) :
    (runtimeAllocate caller noQuantum m ell width).quantumTime path = 0 := by
  let allocated : Circuit Model caller (bankContext caller noQuantum width) :=
    .prepareZero caller caller.canonicalFreshKey (Physical.qubits width).toQuantum
      caller.runtimeCtx_canonicalFreshKey_fresh (preparationDisjoint caller noQuantum width)
  let retained := MeasurementCells.allocate (model := Model) (bankContext caller noQuantum width)
    2 (resultBits m ell + (width - 2))
  let components : allocated.Path × retained.Path := path
  have allocatedTime : allocated.quantumTime components.1 = 0 :=
    Circuit.quantumTime_prepareZero caller caller.canonicalFreshKey
      (Physical.qubits width).toQuantum caller.runtimeCtx_canonicalFreshKey_fresh
      (preparationDisjoint caller noQuantum width) components.1
  have retainedTime : retained.quantumTime components.2 = 0 :=
    MeasurementCells.allocate_depth (model := Model) (bankContext caller noQuantum width) 2
      (resultBits m ell + (width - 2)) Resource.Event.quantumDuration components.2
  exact (Circuit.quantumTime_seq allocated retained components.1 components.2).trans
    (congrArg₂ (fun a b : Nat => a + b) allocatedTime retainedTime)

/-- Quantum gate time is charged on every actual path, independently of modulus data. -/
lemma runtimePrepare_time (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell width : Nat)
    (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (path : (runtimePrepare caller noQuantum m ell width modulus).Path) :
    (runtimePrepare caller noQuantum m ell width modulus).quantumTime path ≤ 1 := by
  let allocated := runtimeAllocate caller noQuantum m ell width
  let loaded := seedProgram width (context_wires caller noQuantum m ell width)
    (PreparationObservation.preparedInput caller noQuantum m ell width modulus)
  let components : allocated.Path × loaded.Path := path
  have allocatedTime : allocated.quantumTime components.1 = 0 :=
    runtimeAllocate_time caller noQuantum m ell width components.1
  have loadedTime : loaded.quantumTime components.2 ≤ 1 :=
    seedProgram_time width (context_wires caller noQuantum m ell width)
      (PreparationObservation.preparedInput caller noQuantum m ell width modulus) components.2
  exact (Circuit.quantumTime_seq allocated loaded components.1 components.2).trans_le
    ((Nat.add_le_add allocatedTime.le loadedTime).trans_eq (Nat.zero_add 1))

/-- Every original physical bank wire contributes its actual preparation occurrence. -/
lemma runtimeAllocate_trace (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell width : Nat)
    (path : (runtimeAllocate caller noQuantum m ell width).Path) :
    (runtimeAllocate caller noQuantum m ell width).eventTrace path =
      List.replicate (2 * width + 4) (Resource.Event.preparation (model := Model) (2 : ℕ+)) := by
  let allocated : Circuit Model caller (bankContext caller noQuantum width) :=
    .prepareZero caller caller.canonicalFreshKey (Physical.qubits width).toQuantum
      caller.runtimeCtx_canonicalFreshKey_fresh (preparationDisjoint caller noQuantum width)
  let retained := MeasurementCells.allocate (model := Model) (bankContext caller noQuantum width)
    2 (resultBits m ell + (width - 2))
  let components : allocated.Path × retained.Path := path
  have cells : retained.eventTrace components.2 = [] :=
    MeasurementCells.allocate_eventTrace (model := Model) (bankContext caller noQuantum width)
      2 (resultBits m ell + (width - 2)) components.2
  have bank := ZeroPreparation.zeroPreparation_uniform_trace AlgorithmGate.model .empty
    (Physical.qubits width).toQuantum 2 (fun _ => rfl) BitWord.model .empty
  calc
    _ = ZeroPreparation.eventTrace AlgorithmGate.model .empty
        (Physical.qubits width).toQuantum BitWord.model .empty ++
          retained.eventTrace components.2 := rfl
    _ = List.replicate (2 * width + 4)
        (Resource.Event.preparation (model := Model) (2 : ℕ+)) ++ [] :=
      congrArg₂ (fun a b => a ++ b) bank cells
    _ = _ := List.append_nil _

/-- Both paid classical loader events and the selected quantum arm follow the bank events. -/
lemma runtimePrepare_trace (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell width : Nat)
    (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (path : (runtimePrepare caller noQuantum m ell width modulus).Path) :
    (runtimePrepare caller noQuantum m ell width modulus).eventTrace path =
      List.replicate (2 * width + 4) (Resource.Event.preparation (model := Model) (2 : ℕ+)) ++
        (seedProgram width (context_wires caller noQuantum m ell width)
          (PreparationObservation.preparedInput caller noQuantum m ell width modulus)).eventTrace
            path.2 := by
  change _ ++ _ = _
  rw [runtimeAllocate_trace]

lemma runtimeAllocate_resident (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell width : Nat)
    (path : (runtimeAllocate caller noQuantum m ell width).Path) :
    (runtimeAllocate caller noQuantum m ell width).peakResidentSpace path ≤
      (Stage.StageCtx caller noQuantum m ell width).residentSpace := by
  let allocated : Circuit Model caller (bankContext caller noQuantum width) :=
    .prepareZero caller caller.canonicalFreshKey (Physical.qubits width).toQuantum
      caller.runtimeCtx_canonicalFreshKey_fresh (preparationDisjoint caller noQuantum width)
  let retained := MeasurementCells.allocate (model := Model) (bankContext caller noQuantum width)
    2 (resultBits m ell + (width - 2))
  let components : allocated.Path × retained.Path := path
  have bankPeak := Circuit.prepare_peakResidentSpace (gates := AlgorithmGate.model)
    (oracles := .empty) (operations := BitWord.model) (classicalOracles := .empty)
    caller caller.canonicalFreshKey (Physical.qubits width).toQuantum
    caller.runtimeCtx_canonicalFreshKey_fresh (preparationDisjoint caller noQuantum width)
      components.1
  change allocated.peakResidentSpace components.1 =
    (bankContext caller noQuantum width).residentSpace at bankPeak
  have bankLe := MeasurementCells.context_residentSpace_mono
    (bankContext caller noQuantum width) 2
    (used := 0) (count := resultBits m ell + (width - 2)) (Nat.zero_le _)
  have retainedLe := MeasurementCells.allocate_peakResidentSpace (model := Model)
    (bankContext caller noQuantum width) 2 (resultBits m ell + (width - 2)) components.2
  exact (Circuit.peakResidentSpace_seq allocated retained components).trans_le
    (SpacePool.max_le (bankPeak.trans_le bankLe) retainedLe)

lemma runtimeAllocate_auxiliary (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell width : Nat)
    (path : (runtimeAllocate caller noQuantum m ell width).Path) :
    (runtimeAllocate caller noQuantum m ell width).peakAuxiliarySpace path ≤
      (Stage.StageCtx caller noQuantum m ell width).auxiliarySpace := by
  let allocated : Circuit Model caller (bankContext caller noQuantum width) :=
    .prepareZero caller caller.canonicalFreshKey (Physical.qubits width).toQuantum
      caller.runtimeCtx_canonicalFreshKey_fresh (preparationDisjoint caller noQuantum width)
  let retained := MeasurementCells.allocate (model := Model) (bankContext caller noQuantum width)
    2 (resultBits m ell + (width - 2))
  let components : allocated.Path × retained.Path := path
  have bankPeak := Circuit.prepare_peakAuxiliarySpace (gates := AlgorithmGate.model)
    (oracles := .empty) (operations := BitWord.model) (classicalOracles := .empty)
    caller caller.canonicalFreshKey (Physical.qubits width).toQuantum
    caller.runtimeCtx_canonicalFreshKey_fresh (preparationDisjoint caller noQuantum width)
      components.1
  change allocated.peakAuxiliarySpace components.1 =
    (bankContext caller noQuantum width).auxiliarySpace at bankPeak
  have bankLe := MeasurementCells.context_auxiliarySpace_mono
    (bankContext caller noQuantum width) 2
    (used := 0) (count := resultBits m ell + (width - 2)) (Nat.zero_le _)
  have retainedLe := MeasurementCells.allocate_peakAuxiliarySpace (model := Model)
    (bankContext caller noQuantum width) 2 (resultBits m ell + (width - 2)) components.2
  exact (Circuit.peakAuxiliarySpace_seq allocated retained components).trans_le
    (SpacePool.max_le (bankPeak.trans_le bankLe) retainedLe)

/-- All outputs and vents coexist with both real positive-width loader cells. -/
lemma runtimePrepare_resident (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell width : Nat)
    (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (path : (runtimePrepare caller noQuantum m ell width modulus).Path) :
    (runtimePrepare caller noQuantum m ell width modulus).peakResidentSpace path =
      if width = 0 then (Stage.StageCtx caller noQuantum m ell width).residentSpace else
        SpacePool.ofShape .bit + (SpacePool.ofShape (.unsignedWord (width + 1)) +
          (Stage.StageCtx caller noQuantum m ell width).residentSpace) := by
  let loaded := seedProgram width (context_wires caller noQuantum m ell width)
    (PreparationObservation.preparedInput caller noQuantum m ell width modulus)
  let allocated := runtimeAllocate caller noQuantum m ell width
  let components : allocated.Path × loaded.Path := path
  have finalPeak := seedProgram_resident width (context_wires caller noQuantum m ell width)
    (PreparationObservation.preparedInput caller noQuantum m ell width modulus) components.2
  have initialLe : (Stage.StageCtx caller noQuantum m ell width).residentSpace ≤
      (if width = 0 then (Stage.StageCtx caller noQuantum m ell width).residentSpace else
        SpacePool.ofShape .bit + (SpacePool.ofShape (.unsignedWord (width + 1)) +
          (Stage.StageCtx caller noQuantum m ell width).residentSpace)) := by
    split
    · exact le_rfl
    · intro axis
      change _ ≤ SpacePool.ofShape .bit axis +
        (SpacePool.ofShape (.unsignedWord (width + 1)) axis + _)
      omega
  have allocatedLe := runtimeAllocate_resident caller noQuantum m ell width components.1
  exact (Circuit.peakResidentSpace_seq allocated loaded components).trans
    ((SpacePool.max_eq_right (allocatedLe.trans
      (initialLe.trans_eq finalPeak.symm))).trans finalPeak)

/-- Fixed auxiliary roles include the same complete retained and loader storage. -/
lemma runtimePrepare_auxiliary (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell width : Nat)
    (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (path : (runtimePrepare caller noQuantum m ell width modulus).Path) :
    (runtimePrepare caller noQuantum m ell width modulus).peakAuxiliarySpace path =
      if width = 0 then (Stage.StageCtx caller noQuantum m ell width).auxiliarySpace else
        SpacePool.ofShape .bit + (SpacePool.ofShape (.unsignedWord (width + 1)) +
          (Stage.StageCtx caller noQuantum m ell width).auxiliarySpace) := by
  let loaded := seedProgram width (context_wires caller noQuantum m ell width)
    (PreparationObservation.preparedInput caller noQuantum m ell width modulus)
  let allocated := runtimeAllocate caller noQuantum m ell width
  let components : allocated.Path × loaded.Path := path
  have finalPeak := seedProgram_auxiliary width (context_wires caller noQuantum m ell width)
    (PreparationObservation.preparedInput caller noQuantum m ell width modulus) components.2
  have initialLe : (Stage.StageCtx caller noQuantum m ell width).auxiliarySpace ≤
      (if width = 0 then (Stage.StageCtx caller noQuantum m ell width).auxiliarySpace else
        SpacePool.ofShape .bit + (SpacePool.ofShape (.unsignedWord (width + 1)) +
          (Stage.StageCtx caller noQuantum m ell width).auxiliarySpace)) := by
    split
    · exact le_rfl
    · intro axis
      change _ ≤ SpacePool.ofShape .bit axis +
        (SpacePool.ofShape (.unsignedWord (width + 1)) axis + _)
      omega
  have allocatedLe := runtimeAllocate_auxiliary caller noQuantum m ell width components.1
  exact (Circuit.peakAuxiliarySpace_seq allocated loaded components).trans
    ((SpacePool.max_eq_right (allocatedLe.trans
      (initialLe.trans_eq finalPeak.symm))).trans finalPeak)

end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation
