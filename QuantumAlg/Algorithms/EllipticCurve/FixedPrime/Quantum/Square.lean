/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Kernel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Square.Physical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Accumulate.Square.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Schedule.Time
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Schedule.Resources
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Resources.Empty

/-! # Actual sparse inverse square, including both source traversals and both copies -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost

noncomputable section

open Execution EncodedBit GateSpec
open Arithmetic.Sparse.Horner
open Arithmetic.Sparse.Accumulate
open Arithmetic.Point.Window.Query.Sparse

private abbrev NativeEvent := Resource.Event (.quantum AlgorithmGate.model .empty)

def Kernel.squareGates (k : Kernel) (w : Nat) (c : AlgorithmGate.Coordinate) : Nat :=
  let copy := if c = .cnot then w else 0
  copy + (k.product w c + (w - 1) * k.double c + copy)

def Kernel.squareTime (k : Kernel) (w : Nat) : Nat :=
  let first := duration k.add + 2
  let step := duration k.double
  w + (first + (w - 1) * (step + first) + (w - 1) * step + w)

variable {p : Arithmetic.Sparse.Parameters} {k : Kernel} (h : Valid p k)

section

variable {Saved : Type} (saved : BinaryLabelEncoding Saved) (outer : EncodedBit saved)
  (odd : Arithmetic.Sparse.modulus p % 2 = 1)

include h in
private lemma additionStageCount (port : MultiplierPort p saved)
    (distinct : (operandSavedBit p saved outer).wire ≠ (operandMultiplierBit p saved port).wire)
    (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (stageProgram p saved port outer distinct).eventCost = k.selected coordinate := by
  cases coordinate with
  | toffoli =>
    exact (stage_toffoli_count p saved port outer distinct).trans
      (congrArg (· + 2) (h.add .toffoli))
  | cnot => exact (stage_cnot_count p saved port outer distinct).trans (h.add .cnot)
  | singleQubit => exact (stage_x_count p saved port outer distinct).trans (h.add .singleQubit)

variable (multiplier : RetainedMultiplier p saved)
  (distinct : ∀ index, (operandSavedBit p saved outer).wire ≠
    (operandMultiplierBit p saved (.retained (multiplier.bits index))).wire)

include h in
private lemma forward_mac_count (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (forwardProgram p odd saved multiplier outer distinct).eventCost =
        k.product (Arithmetic.Sparse.width p) coordinate := by
  let event : NativeEvent := .gate coordinate
  refine (Schedule.scan_count (w := Arithmetic.Sparse.width p) event
    (sourceDoublingProgram p odd saved)
    (fun i => stageProgram p saved (.retained (multiplier.bits i)) outer (distinct i))
    (k.selected coordinate)
    (fun i => additionStageCount h saved outer _ (distinct i) coordinate)).trans ?_
  rw [sourceDoubling_eventCost, h.double odd coordinate]
  rfl

include h in
private lemma inverse_mac_count (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (Arithmetic.Sparse.Accumulate.Inverse.program p odd saved multiplier outer distinct
        ).eventCost = k.product (Arithmetic.Sparse.width p) coordinate +
          (Arithmetic.Sparse.width p - 1) * k.double coordinate := by
  unfold Arithmetic.Sparse.Accumulate.Inverse.program
  rw [AlgorithmGate.algorithmGate_emptyAdjoints_eventCost]
  unfold Arithmetic.Sparse.Accumulate.program restorationProgram
  rw [UnitaryCircuit.seq_eventCost, ResourcePool.count_add,
    forward_mac_count h saved outer odd multiplier distinct, UnitaryCircuit.iterate_eventCost,
    ResourcePool.count_nsmul, inverseSourceDoubling_event_count, h.double odd coordinate]

include h in
private lemma forward_source_time :
    (sourceDoublingProgram p odd saved).evaluatedEventDepth Resource.Event.quantumDuration =
      (duration k.double) :=
  ((UnitaryCircuit.placeAt_evaluatedEventDepth _ _ _ _ _ _).trans
    (operandDoubling_quantumTime p odd saved)).trans (h.double_length odd)

include h in
private lemma reverse_source_time :
    (inverseSourceDoublingProgram p odd saved).evaluatedEventDepth Resource.Event.quantumDuration =
      (duration k.double) :=
  ((UnitaryCircuit.placeAt_evaluatedEventDepth _ _ _ _ _ _).trans
    (operandInverseDoubling_quantumTime p odd saved)).trans (h.double_length odd)

include h in
private lemma forward_mac_time :
    (forwardProgram p odd saved multiplier outer distinct).evaluatedEventDepth
      Resource.Event.quantumDuration =
        (duration k.add + 2) +
          (Arithmetic.Sparse.width p - 1) * (duration k.double + (duration k.add + 2)) := by
  apply depth_ofFn_width (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Arithmetic.Sparse.atLeastTwo p))
  intro index
  exact conditional_depth (index.val = 0) _ _ (duration k.double) (duration k.add + 2)
    (forward_source_time h saved odd)
    ((stage_quantumTime p saved outer (.retained (multiplier.bits index)) (distinct index)).trans
      (congrArg (· + 2) h.add_length))

include h in
private lemma restore_mac_time :
    (restorationProgram p odd saved).evaluatedEventDepth Resource.Event.quantumDuration =
      (Arithmetic.Sparse.width p - 1) * (duration k.double) := by
  unfold UnitaryCircuit.evaluatedEventDepth restorationProgram
  rw [UnitaryCircuit.iterate_eventDepth, DepthExpr.depthEval_iterate]
  exact congrArg ((Arithmetic.Sparse.width p - 1) * ·) (reverse_source_time h saved odd)

include h in
private lemma inverse_mac_time :
    (Arithmetic.Sparse.Accumulate.Inverse.program p odd saved multiplier outer distinct
      ).evaluatedEventDepth Resource.Event.quantumDuration =
        (duration k.add + 2) +
          (Arithmetic.Sparse.width p - 1) * (duration k.double + (duration k.add + 2)) +
          (Arithmetic.Sparse.width p - 1) * duration k.double := by
  unfold Arithmetic.Sparse.Accumulate.Inverse.program
  rw [AlgorithmGate.algorithmGate_emptyAdjoints_quantumTime]
  exact (UnitaryCircuit.evaluatedEventDepth_seq _ _ _).trans
    (congrArg₂ Nat.add (forward_mac_time h saved outer odd multiplier distinct)
      (restore_mac_time h saved odd))

end

section

open Arithmetic.Sparse.Accumulate.Square

variable {Rest : Type} (rest : BinaryLabelEncoding Rest)

private lemma xor_events {Raw : Type} {encoding : BinaryLabelEncoding Raw} {width : Nat}
    (source target : EncodedBit.Word encoding width)
    (distinct : ∀ index, (source.bit index).wire ≠ (target.bit index).wire) :
    (Word.xorIntoGates source target distinct).map (GateSpec.event .empty) =
      List.replicate width (.gate .cnot : NativeEvent) := by
  rw [Word.xorIntoGates, List.map_ofFn]
  have constant : (GateSpec.event .empty ∘
      fun i : Fin width => GateSpec.cnot (source.bit i) (target.bit i) (distinct i)) =
        (fun _ : Fin width => (.gate .cnot : NativeEvent)) := by
    funext i
    rfl
  rw [constant, List.ofFn_const]

private lemma copy_count (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (copyProgram p rest).eventCost =
        (if coordinate = .cnot then Arithmetic.Sparse.width p else 0) := by
  unfold copyProgram
  rw [programList_eventCost, copyGates, xor_events, ResourcePool.ofList_replicate,
    ResourcePool.count_scale, ResourcePool.count_singleton]
  cases coordinate <;> simp

private lemma uncopy_count (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (uncopyProgram p rest).eventCost =
        (if coordinate = .cnot then Arithmetic.Sparse.width p else 0) := by
  have equal : ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (uncopyProgram p rest).eventCost =
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
        (copyProgram p rest).eventCost := by
    simp only [uncopyProgram, copyProgram, programList_eventCost, ResourcePool.count_ofList,
      uncopyGates, List.map_reverse, List.count_reverse]
  exact equal.trans (copy_count (p := p) rest coordinate)

private lemma copy_time :
    (copyProgram p rest).evaluatedEventDepth Resource.Event.quantumDuration =
      Arithmetic.Sparse.width p :=
  (programList_quantumTime (QubitLayout.canonical _) .empty _).trans
    (Word.xorIntoGates_length _ _ _)

private lemma uncopy_time :
    (uncopyProgram p rest).evaluatedEventDepth Resource.Event.quantumDuration =
      Arithmetic.Sparse.width p :=
  (programList_quantumTime (QubitLayout.canonical _) .empty _).trans
    ((List.length_reverse (as := copyGates p rest)).trans (Word.xorIntoGates_length _ _ _))

include h in
private lemma square_kernel_count (odd : Arithmetic.Sparse.modulus p % 2 = 1)
    (outer : EncodedBit rest) (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (Arithmetic.Sparse.Accumulate.Square.program p odd rest outer).eventCost =
        k.squareGates (Arithmetic.Sparse.width p) coordinate := by
  unfold Arithmetic.Sparse.Accumulate.Square.program Kernel.squareGates
  simp only [UnitaryCircuit.seq_eventCost, ResourcePool.count_add, copy_count, uncopy_count,
    inverse_mac_count h]

include h in
private lemma square_kernel_time (odd : Arithmetic.Sparse.modulus p % 2 = 1)
    (outer : EncodedBit rest) :
    (Arithmetic.Sparse.Accumulate.Square.program p odd rest outer).evaluatedEventDepth
      Resource.Event.quantumDuration  = k.squareTime (Arithmetic.Sparse.width p) := by
  unfold Arithmetic.Sparse.Accumulate.Square.program Kernel.squareTime
  simp only [UnitaryCircuit.evaluatedEventDepth_seq, copy_time, inverse_mac_time h, uncopy_time]

end

variable {w : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Arithmetic.Point.Call.Sparse.Parameters p w ctx)

private lemma physicalSquare_eventTrace :
    (SubtractSquare.program physical).eventTrace =
      (Arithmetic.Sparse.Accumulate.Square.program p physical.odd
        (Arithmetic.Point.Placement.restEncoding physical.within SubtractSquare.ports)
        (SubtractSquare.outer physical)).eventTrace :=
  (Arithmetic.Point.Window.suffixProgram_eventTrace w _).trans
    (Arithmetic.Point.Native.SparseAccumulate.Square.point_sparse_square_event_trace p
      physical.within SubtractSquare.ports physical.odd (SubtractSquare.outer physical))

include h in
lemma common_square_count (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      (SubtractSquare.program physical).eventCost =
        k.squareGates (Arithmetic.Sparse.width p) coordinate := by
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost,
    physicalSquare_eventTrace,
    UnitaryCircuit.ofList_eventTrace_eq_eventCost]
  exact square_kernel_count h _ physical.odd _ coordinate

include h in
lemma common_square_time :
    (SubtractSquare.program physical).evaluatedEventDepth Resource.Event.quantumDuration =
      k.squareTime (Arithmetic.Sparse.width p) := by
  unfold SubtractSquare.program
  rw [Arithmetic.Point.Window.suffixProgram_quantumTime]
  let placement := Arithmetic.Point.Placement.layout physical.within SubtractSquare.ports
  let rest := Arithmetic.Point.Placement.restEncoding physical.within SubtractSquare.ports
  let program := Arithmetic.Sparse.Accumulate.Square.program p physical.odd rest
    (SubtractSquare.outer physical)
  have placed := placement.place_evaluatedEventDepth program Resource.Event.quantumDuration
  exact placed.trans (square_kernel_time h rest physical.odd (SubtractSquare.outer physical))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost
