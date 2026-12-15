/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Resources.QuantumTime.Precise
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Resources.Precise
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Clean.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Save.Sparse.Selected.Resources

/-! # Actual fixed Sparse Call native coordinates and scheduled time on the complete bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Parameters.NativeResources
noncomputable section
open Execution EncodedBit MAU.Inversion.SharedEEA.Scanned
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  {services : ClassicalOracleModel} (physical : Parameters params capacity ctx)

lemma native_count (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum)
    (coordinate : AlgorithmGate.Coordinate)
    (path : (physical.native (services := services) program).Path) :
    ResourcePool.count (model := Control.model services) (.gate coordinate)
      ((physical.native (services := services) program).resourcePool path) =
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
        program.eventCost := by
  unfold Parameters.native MeasuredUncompute.Recompute.Hybrid.Native.native at path ⊢
  change ResourcePool.count (model := Control.model services) (.gate coordinate)
    (ResourcePool.ofList ((StoredPhase.nativeAt (QubitLayout.canonical _) physical.sameWires
      program).eventTrace BitWord.model services)) = _
  rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost _ BitWord.model services,
    UnitaryCircuit.unitaryCircuit_event_count_classical_context, StoredPhase.nativeAt,
    unitaryOfEqualWires_cost]

lemma suffix_count (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum)
    (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (Window.suffixProgram capacity program).eventCost =
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
        program.eventCost := by
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost, Window.suffixProgram_eventTrace,
    UnitaryCircuit.ofList_eventTrace_eq_eventCost]

/-- The original intrinsic normal EEA is completed before any capacity placement. -/
def eeaCount (coordinate : AlgorithmGate.Coordinate) : Nat :=
  ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
    (ControlledResidentNormal.program (Arithmetic.Sparse.modulus params)
      physical.nontrivial).eventCost

lemma normal_count (coordinate : AlgorithmGate.Coordinate)
    (path : (physical.native (services := services) physical.normalProgram).Path) :
    ResourcePool.count (model := Control.model services) (.gate coordinate)
      ((physical.native (services := services) physical.normalProgram).resourcePool path) =
      eeaCount physical coordinate := by
  rw [native_count, Parameters.normalProgram, suffix_count]
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost, Inversion.Normal.program_eventTrace,
    UnitaryCircuit.ofList_eventTrace_eq_eventCost]
  rfl

lemma forward_count (coordinate : AlgorithmGate.Coordinate)
    (path : (physical.native (services := services) physical.forwardProgram).Path) :
    ResourcePool.count (model := Control.model services) (.gate coordinate)
      ((physical.native (services := services) physical.forwardProgram).resourcePool path) =
      eeaCount physical coordinate := by
  rw [native_count, Parameters.forwardProgram, suffix_count]
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost, Inversion.Reuse.forward_eventTrace,
    ControlledResidentReuse.forward_eventTrace, UnitaryCircuit.ofList_eventTrace_eq_eventCost]
  rfl

lemma backward_count (coordinate : AlgorithmGate.Coordinate)
    (path : (physical.native (services := services) physical.backwardProgram).Path) :
    ResourcePool.count (model := Control.model services) (.gate coordinate)
      ((physical.native (services := services) physical.backwardProgram).resourcePool path) =
      eeaCount physical coordinate := by
  rw [native_count, Parameters.backwardProgram, suffix_count]
  have same := (ControlledResidentReuse.WidthPlacement.backward_eventCost
    (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin physical.nontrivial).trans
    (ControlledResidentReuse.WidthPlacement.forward_eventCost
      (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin physical.nontrivial)
  have forward : (ControlledResidentReuse.forward (Arithmetic.Sparse.modulus params)
      physical.nontrivial).eventCost =
      (ControlledResidentNormal.program (Arithmetic.Sparse.modulus params)
        physical.nontrivial).eventCost := by
    rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost,
      ControlledResidentReuse.forward_eventTrace, UnitaryCircuit.ofList_eventTrace_eq_eventCost]
  exact congrArg (ResourcePool.count (model := .quantum AlgorithmGate.model .empty)
    (.gate coordinate)) (same.trans forward)

omit physical in
private lemma save_program_count (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (selector : Save.Inactive.Selected.Selector capacity)
    (outside : selector.bit.wire ∉ Set.range
      (Placement.subsystem within Save.Sparse.Selected.ports).wires)
    (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (Save.Sparse.Selected.program params within odd selector outside).eventCost =
      Native.SparseClean.Resources.count params odd coordinate +
        (if coordinate = .toffoli then capacity else
          if coordinate = .singleQubit then 2 else 0) := by
  have horner := Native.SparseClean.Resources.program_count params within
    Save.Sparse.Selected.ports odd (Save.Sparse.Selected.savedControl within selector outside)
    .retained coordinate
  cases coordinate with
  | toffoli =>
      exact (Save.Sparse.Selected.program_toffoli_count params within odd selector outside).trans
        (congrArg (fun value => value + capacity) horner)
  | cnot =>
      exact (Save.Sparse.Selected.program_cnot_count params within odd selector outside).trans
        (horner.trans (Nat.add_zero _).symm)
  | singleQubit =>
      exact (Save.Sparse.Selected.program_x_count params within odd selector outside).trans
        (congrArg (fun value => value + 2) horner)

omit physical in
private lemma phase_program_count (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (bit : EncodedBit (Frame.encoding capacity))
    (outside : bit.wire ∉ Set.range (Placement.subsystem within Phase.Sparse.ports).wires)
    (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (Phase.Sparse.compute params within odd bit outside).eventCost =
      Native.SparseClean.Resources.count params odd coordinate :=
  Native.SparseClean.Resources.program_count params within Phase.Sparse.ports odd
    (Phase.Sparse.savedControl within bit outside) .retained coordinate

lemma save_count (kind : Kind) (coordinate : AlgorithmGate.Coordinate)
    (path : (physical.native (services := services) (physical.saveProgram kind)).Path) :
    ResourcePool.count (model := Control.model services) (.gate coordinate)
      ((physical.native (services := services) (physical.saveProgram kind)).resourcePool path) =
      Native.SparseClean.Resources.count params physical.odd coordinate +
        (if coordinate = .toffoli then capacity else
          if coordinate = .singleQubit then 2 else 0) := by
  rw [native_count, Parameters.saveProgram, suffix_count]
  exact save_program_count params physical.within physical.odd
    (physical.selector kind) (physical.selector_save_outside kind) coordinate

lemma phase_count (kind : Kind) (coordinate : AlgorithmGate.Coordinate)
    (path : (physical.native (services := services) (physical.phaseProgram kind)).Path) :
    ResourcePool.count (model := Control.model services) (.gate coordinate)
      ((physical.native (services := services) (physical.phaseProgram kind)).resourcePool path) =
      Native.SparseClean.Resources.count params physical.odd coordinate := by
  have native := native_count physical (physical.phaseProgram kind) coordinate path
  have pure := suffix_count (Phase.Sparse.compute params physical.within physical.odd
    (physical.selector kind).bit (physical.selector_phase_outside kind)) coordinate
  have kernel := phase_program_count params physical.within physical.odd
    (physical.selector kind).bit (physical.selector_phase_outside kind) coordinate
  exact native.trans (pure.trans kernel)

lemma phase_reverse_count (kind : Kind) (coordinate : AlgorithmGate.Coordinate)
    (path : (physical.native (services := services) (physical.phaseReverseProgram kind)).Path) :
    ResourcePool.count (model := Control.model services) (.gate coordinate)
      ((physical.native (services := services) (physical.phaseReverseProgram kind)).resourcePool
        path) = Native.SparseClean.Resources.count params physical.odd coordinate := by
  have reversed := AlgorithmGate.algorithmGate_emptyAdjoints_eventCost
    (physical.phaseProgram kind)
  have native := native_count physical (physical.phaseReverseProgram kind) coordinate path
  have pure := suffix_count (Phase.Sparse.compute params physical.within physical.odd
    (physical.selector kind).bit (physical.selector_phase_outside kind)) coordinate
  have kernel := phase_program_count params physical.within physical.odd
    (physical.selector kind).bit (physical.selector_phase_outside kind) coordinate
  exact native.trans ((congrArg
    (ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate))
      reversed).trans (pure.trans kernel))

/-- Source-program scalar ledger of the actual fixed Call; numerical caps are separate. -/
def bound (kind : Kind) (coordinate : AlgorithmGate.Coordinate) : Nat :=
  2 * (eeaCount physical coordinate + 2 * Control.PreciseResources.transferCount
    (if kind = .division then .temporary else .normal) coordinate physical.width) +
    (Native.SparseClean.Resources.count params physical.odd coordinate +
      (if coordinate = .toffoli then capacity else
        if coordinate = .singleQubit then 2 else 0)) +
    (2 * Native.SparseClean.Resources.count params physical.odd coordinate +
      PreciseNativeCounts.maskBound coordinate capacity) +
    PreciseNativeCounts.resetBound coordinate capacity +
    PreciseNativeCounts.swapBound coordinate capacity

lemma code_count_le (kind : Kind) (coordinate : AlgorithmGate.Coordinate)
    (path : (physical.code (services := services) kind).Path) :
    ResourcePool.count (model := Control.model services) (.gate coordinate)
      ((physical.code (services := services) kind).resourcePool path) ≤
      bound physical kind coordinate := by
  unfold Parameters.code at path ⊢
  exact PreciseNativeCounts.code_gate_count_le physical.frame physical.children
    coordinate physical.stream physical.width physical.widthBound
    (eeaCount physical coordinate)
    (Native.SparseClean.Resources.count params physical.odd coordinate +
      (if coordinate = .toffoli then capacity else
        if coordinate = .singleQubit then 2 else 0))
    (Native.SparseClean.Resources.count params physical.odd coordinate)
    (fun child => (normal_count physical coordinate child).le)
    (fun child => (forward_count physical coordinate child).le)
    (fun child => (backward_count physical coordinate child).le)
    (fun selected child => (save_count physical selected coordinate child).le)
    (fun selected child => (phase_count physical selected coordinate child).le)
    (fun selected child => (phase_reverse_count physical selected coordinate child).le) kind path
lemma native_time (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum)
    (path : (physical.native (services := services) program).Path) :
    (physical.native (services := services) program).quantumTime path =
      program.evaluatedEventDepth Resource.Event.quantumDuration := by
  unfold Parameters.native MeasuredUncompute.Recompute.Hybrid.Native.native
  change DepthExpr.depthEval Resource.Event.quantumDuration
    ((StoredPhase.nativeAt (QubitLayout.canonical _) physical.sameWires program).eventDepth
      BitWord.model services) = _
  rw [StoredPhase.nativeAt, unitaryOfEqualWires_depth,
    UnitaryCircuit.unitaryCircuit_quantumDuration_classical_context]

def eeaTime : Nat :=
  (ControlledResidentNormal.program (Arithmetic.Sparse.modulus params)
    physical.nontrivial).evaluatedEventDepth Resource.Event.quantumDuration

lemma normal_time
    (path : (physical.native (services := services) physical.normalProgram).Path) :
    (physical.native (services := services) physical.normalProgram).quantumTime path =
      eeaTime physical := by
  rw [native_time, Parameters.normalProgram, Window.suffixProgram_quantumTime,
    Inversion.Normal.program_quantumTime]
  rfl

lemma forward_time
    (path : (physical.native (services := services) physical.forwardProgram).Path) :
    (physical.native (services := services) physical.forwardProgram).quantumTime path =
      eeaTime physical := by
  rw [native_time, Parameters.forwardProgram, Window.suffixProgram_quantumTime,
    Inversion.Reuse.forward_quantumTime, ControlledResidentReuse.forward_quantumTime]
  rfl

lemma backward_time
    (path : (physical.native (services := services) physical.backwardProgram).Path) :
    (physical.native (services := services) physical.backwardProgram).quantumTime path =
      eeaTime physical := by
  rw [native_time, Parameters.backwardProgram, Window.suffixProgram_quantumTime]
  exact (ControlledResidentReuse.WidthPlacement.backward_quantumTime
    (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin physical.nontrivial).trans
    ((ControlledResidentReuse.WidthPlacement.forward_quantumTime
      (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
        physical.nontrivial).trans
      (ControlledResidentReuse.forward_quantumTime _ _))

omit physical in
private lemma save_program_time (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (selector : Save.Inactive.Selected.Selector capacity)
    (outside : selector.bit.wire ∉ Set.range
      (Placement.subsystem within Save.Sparse.Selected.ports).wires) :
    (Save.Sparse.Selected.program params within odd selector outside).evaluatedEventDepth
      Resource.Event.quantumDuration = Native.SparseClean.Resources.time params odd +
        (capacity + 2) :=
  (Save.Sparse.Selected.program_quantumTime params within odd selector outside).trans
    (congrArg (fun value => value + (capacity + 2))
      (Native.SparseClean.Resources.program_time params within Save.Sparse.Selected.ports odd
        (Save.Sparse.Selected.savedControl within selector outside) .retained))

omit physical in
private lemma phase_program_time (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (bit : EncodedBit (Frame.encoding capacity))
    (outside : bit.wire ∉ Set.range (Placement.subsystem within Phase.Sparse.ports).wires) :
    (Phase.Sparse.compute params within odd bit outside).evaluatedEventDepth
      Resource.Event.quantumDuration = Native.SparseClean.Resources.time params odd :=
  Native.SparseClean.Resources.program_time params within Phase.Sparse.ports odd
    (Phase.Sparse.savedControl within bit outside) .retained

lemma save_time (kind : Kind)
    (path : (physical.native (services := services) (physical.saveProgram kind)).Path) :
    (physical.native (services := services) (physical.saveProgram kind)).quantumTime path =
      Native.SparseClean.Resources.time params physical.odd + (capacity + 2) := by
  rw [native_time, Parameters.saveProgram, Window.suffixProgram_quantumTime]
  exact save_program_time params physical.within physical.odd
    (physical.selector kind) (physical.selector_save_outside kind)

lemma phase_time (kind : Kind)
    (path : (physical.native (services := services) (physical.phaseProgram kind)).Path) :
    (physical.native (services := services) (physical.phaseProgram kind)).quantumTime path =
      Native.SparseClean.Resources.time params physical.odd := by
  have native := native_time physical (physical.phaseProgram kind) path
  have pure := Window.suffixProgram_quantumTime capacity
    (Phase.Sparse.compute params physical.within physical.odd (physical.selector kind).bit
      (physical.selector_phase_outside kind))
  have kernel := phase_program_time params physical.within physical.odd
    (physical.selector kind).bit (physical.selector_phase_outside kind)
  exact native.trans (pure.trans kernel)

lemma phase_reverse_time (kind : Kind)
    (path : (physical.native (services := services) (physical.phaseReverseProgram kind)).Path) :
    (physical.native (services := services) (physical.phaseReverseProgram kind)).quantumTime path =
      Native.SparseClean.Resources.time params physical.odd := by
  have reversed := AlgorithmGate.algorithmGate_emptyAdjoints_quantumTime
    (physical.phaseProgram kind)
  have native := native_time physical (physical.phaseReverseProgram kind) path
  have pure := Window.suffixProgram_quantumTime capacity
    (Phase.Sparse.compute params physical.within physical.odd (physical.selector kind).bit
      (physical.selector_phase_outside kind))
  have kernel := phase_program_time params physical.within physical.odd
    (physical.selector kind).bit (physical.selector_phase_outside kind)
  exact native.trans (reversed.trans (pure.trans kernel))

/-- A scalar source-program time ledger; independent numerical caps are proved separately. -/
def timeBound (kind : Kind) : Nat :=
  2 * (eeaTime physical + 2 * Control.PreciseResources.transferTime
    (if kind = .division then .temporary else .normal) physical.width) +
    (Native.SparseClean.Resources.time params physical.odd + (capacity + 2)) +
    (2 * Native.SparseClean.Resources.time params physical.odd + 4 * capacity + 2) + 2 + 3

lemma code_time_le (kind : Kind)
    (path : (physical.code (services := services) kind).Path) :
    (physical.code (services := services) kind).quantumTime path ≤ timeBound physical kind := by
  unfold Parameters.code at path ⊢
  exact PreciseQuantumResources.code_quantumTime_le physical.frame physical.children
    physical.stream physical.width physical.widthBound (eeaTime physical)
    (Native.SparseClean.Resources.time params physical.odd + (capacity + 2))
    (Native.SparseClean.Resources.time params physical.odd)
    (fun child => (normal_time physical child).le)
    (fun child => (forward_time physical child).le)
    (fun child => (backward_time physical child).le)
    (fun selected child => (save_time physical selected child).le)
    (fun selected child => (phase_time physical selected child).le)
    (fun selected child => (phase_reverse_time physical selected child).le) kind path

/-- Gate cost for any independently certified inverse and product. -/
def gateAllowance (w inversion product : Nat)
    (kind : Kind) (c : AlgorithmGate.Coordinate) (width : Nat) : Nat :=
  2 * (inversion + 2 * Control.PreciseResources.transferCount
    (if kind = .division then .temporary else .normal) c width) +
    (product + (if c = .toffoli then w else if c = .singleQubit then 2 else 0)) +
    (2 * product + PreciseNativeCounts.maskBound c w) +
    PreciseNativeCounts.resetBound c w + PreciseNativeCounts.swapBound c w

/-- The measured transfer uses the real division or multiplication control width. -/
def timeAllowance (w inversion product : Nat) (kind : Kind) (width : Nat) : Nat :=
  2 * (inversion + 2 * Control.PreciseResources.transferTime
    (if kind = .division then .temporary else .normal) width) +
    (product + (w + 2)) + (2 * product + 4 * w + 2) + 2 + 3

lemma bound_le_allowance (kind : Kind) (c : AlgorithmGate.Coordinate)
    {inverse product : Nat} (hi : eeaCount physical c ≤ inverse)
    (hp : Native.SparseClean.Resources.count params physical.odd c = product) :
    bound physical kind c ≤ gateAllowance capacity inverse product kind c physical.width := by
  unfold bound
  rw [hp]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hi _)) _) _) _) _

lemma timeBound_le_allowance (kind : Kind) {inverse product : Nat}
    (hi : eeaTime physical ≤ inverse)
    (hp : Native.SparseClean.Resources.time params physical.odd = product) :
    timeBound physical kind ≤ timeAllowance capacity inverse product kind physical.width := by
  unfold timeBound
  rw [hp]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hi _)) _) _) _) _

end
end Parameters.NativeResources
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
