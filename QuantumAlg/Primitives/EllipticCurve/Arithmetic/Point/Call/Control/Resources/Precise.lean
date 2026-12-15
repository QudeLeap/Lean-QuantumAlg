/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control.Resources.QuantumTime
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Resources

/-! # Exact actual control coordinates and scheduled time, including a one-bit tail -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
namespace Call.Control.PreciseResources
noncomputable section
open Execution EncodedBit

def enableCount : AlgorithmGate.Coordinate → Nat → Nat
  | .toffoli, width => if width = 0 then 0 else Word.OneDirtyLayout.gateCount (width + 1)
  | .cnot, width => if width = 0 then 1 else 0
  | .singleQubit, width => 2 * (width + 1) + 1

def transferCount : Mode → AlgorithmGate.Coordinate → Nat → Nat
  | .normal, coordinate, width => enableCount coordinate width
  | .temporary, coordinate, width =>
      (if coordinate = .cnot then 1 else 0) + enableCount coordinate width

lemma enable_program_count (capacity : Nat) (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (Window.Enable.program capacity stream width bounded).eventCost =
      enableCount coordinate width := by
  by_cases zero : width = 0
  · subst width
    have actual := Window.Enable.single_native_counts capacity stream
    cases coordinate with
    | toffoli => exact actual.1
    | cnot => exact actual.2.1
    | singleQubit => exact actual.2.2
  · have actual := Window.Enable.program_native_counts capacity stream width bounded (by omega)
    cases coordinate with
    | toffoli => simpa only [enableCount, ite_eq_right zero] using actual.1
    | cnot => simpa only [enableCount, ite_eq_right zero] using actual.2.1
    | singleQubit => exact actual.2.2

private lemma append_pool {Data : Type} {encoding : BinaryLabelEncoding Data}
    (physical : QubitLayout encoding.width) (first second : List (GateSpec encoding)) :
    (GateSpec.programList physical .empty (first ++ second)).eventCost =
      (GateSpec.programList physical .empty first).eventCost +
        (GateSpec.programList physical .empty second).eventCost := by
  rw [GateSpec.programList_eventCost, GateSpec.programList_eventCost,
    GateSpec.programList_eventCost, List.map_append, ResourcePool.ofList_append]

private lemma copy_count (capacity : Nat) (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (GateSpec.programList (QubitLayout.canonical (Window.encoding capacity).width) .empty
        [Window.Control.copyGate capacity]).eventCost =
      if coordinate = .cnot then 1 else 0 := by
  classical
  cases coordinate <;> rfl

lemma before_count (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (mode : Mode) (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (before capacity stream width bounded mode).eventCost =
      transferCount mode coordinate width := by
  cases mode with
  | normal =>
      rw [before, Window.Enable.inverseProgram_count, enable_program_count]
      rfl
  | temporary =>
      unfold before Window.Control.prepareProgram Window.Control.prepareGates
      rw [append_pool, ResourcePool.count_add, copy_count]
      change (if coordinate = .cnot then 1 else 0) + ResourcePool.count
        (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
        (Window.Enable.inverseProgram capacity stream width bounded).eventCost = _
      rw [Window.Enable.inverseProgram_count, enable_program_count]
      rfl

lemma after_count (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (mode : Mode) (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (after capacity stream width bounded mode).eventCost =
      transferCount mode coordinate width := by
  cases mode with
  | normal => exact enable_program_count capacity stream width bounded coordinate
  | temporary =>
      unfold after Window.Control.restoreProgram Window.Control.restoreGates
      rw [append_pool, ResourcePool.count_add, copy_count]
      change ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
        (Window.Enable.program capacity stream width bounded).eventCost +
          (if coordinate = .cnot then 1 else 0) = _
      rw [enable_program_count]
      change enableCount coordinate width + (if coordinate = .cnot then 1 else 0) =
        (if coordinate = .cnot then 1 else 0) + enableCount coordinate width
      exact Nat.add_comm _ _

def transferTime : Mode → Nat → Nat
  | .normal, width => 2 * (width + 1) + Word.OneDirtyLayout.gateCount (width + 1) + 1
  | .temporary, width => 2 * (width + 1) + Word.OneDirtyLayout.gateCount (width + 1) + 2

lemma before_time (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (mode : Mode) :
    (before capacity stream width bounded mode).evaluatedEventDepth
      Resource.Event.quantumDuration = transferTime mode width := by
  cases mode with
  | normal => exact Window.Enable.inverseProgram_quantumTime capacity stream width bounded
  | temporary =>
      rw [before, Window.Control.prepareProgram, GateSpec.programList_quantumTime,
        Window.Control.prepareGates, List.length_append, List.length_singleton,
        List.length_reverse, Window.Enable.gates, Window.Enable.toggleGates_length]
      change 1 + (2 * (width + 1) + Word.OneDirtyLayout.gateCount (width + 1) + 1) =
        2 * (width + 1) + Word.OneDirtyLayout.gateCount (width + 1) + 2
      omega

lemma after_time (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (mode : Mode) :
    (after capacity stream width bounded mode).evaluatedEventDepth
      Resource.Event.quantumDuration = transferTime mode width := by
  cases mode with
  | normal => exact Window.Enable.program_quantumTime capacity stream width bounded
  | temporary =>
      rw [after, Window.Control.restoreProgram, GateSpec.programList_quantumTime,
        Window.Control.restoreGates, List.length_append, List.length_singleton,
        Window.Enable.gates, Window.Enable.toggleGates_length]
      change (2 * (width + 1) + Word.OneDirtyLayout.gateCount (width + 1) + 1) + 1 =
        2 * (width + 1) + Word.OneDirtyLayout.gateCount (width + 1) + 2
      omega

variable (capacity : Nat) {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {allowAllocation : Bool} (placement : Placement capacity ctx)

lemma native_count (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum)
    (coordinate : AlgorithmGate.Coordinate)
    (path : (native (services := services) (allowAllocation := allowAllocation)
      capacity placement program).Path) :
    ResourcePool.count (model := model services) (.gate coordinate)
      ((native (services := services) (allowAllocation := allowAllocation)
        capacity placement program).resourcePool path) =
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
        program.eventCost := by
  unfold native at path ⊢
  change ResourcePool.count (model := model services) (.gate coordinate)
    (ResourcePool.ofList
      ((placed capacity placement program).eventTrace BitWord.model services)) = _
  rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost _ BitWord.model services,
    UnitaryCircuit.unitaryCircuit_event_count_classical_context, placed,
    UnitaryCircuit.placeAt_eventCost]

lemma code_count (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (mode : Mode)
    (body : Circuit (model services) ctx ctx allowAllocation)
    (coordinate : AlgorithmGate.Coordinate)
    (path : (code capacity stream width bounded placement mode body).Path) :
    ResourcePool.count (model := model services) (.gate coordinate)
      ((code capacity stream width bounded placement mode body).resourcePool path) =
      ResourcePool.count (model := model services) (.gate coordinate)
        (body.resourcePool path.2.1) + 2 * transferCount mode coordinate width := by
  unfold code at path ⊢
  rw [Circuit.resourcePool_count_seq, Circuit.resourcePool_count_seq,
    native_count, native_count, before_count, after_count]
  omega

lemma code_time (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (mode : Mode)
    (body : Circuit (model services) ctx ctx allowAllocation)
    (path : (code capacity stream width bounded placement mode body).Path) :
    (code capacity stream width bounded placement mode body).quantumTime path =
      body.quantumTime path.2.1 + 2 * transferTime mode width := by
  unfold code at path ⊢
  rcases path with ⟨first, middle, last⟩
  rw [Circuit.quantumTime_seq, Circuit.quantumTime_seq,
    native_quantumTime, native_quantumTime, before_time, after_time]
  dsimp only [Prod.fst, Prod.snd]
  omega
end
end Call.Control.PreciseResources
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
