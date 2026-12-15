/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Reflection.Sparse.Fast.Program
import all QuantumAlg.Primitives.MAU.Addition.TTK.Reflection.Resources
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Size
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Components.Encoded.BitGates.QuantumTime

/-! # Exact native resources of the fixed-modulus two-word reflection -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Reflection.Sparse

noncomputable section

open EncodedBit Native.SparseReflection.Fast MAU.Addition

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)

private lemma positive (p : Arithmetic.Sparse.Parameters) {w : Nat}
    (h : Arithmetic.Sparse.width p ≤ w) : 0 < w := Call.Phase.Enable.capacity_pos p h

private def child := TTK.Reflection.Controlled.program (restEncoding capacity) capacity
  (fastConstant params within) (controlBit capacity (positive params within))
  (borrowedBit capacity) (control_borrowed_ne capacity (positive params within))

def fastOnes := (EncodedBit.Word.constantOneIndices (fastConstant params within)).length

def fastTime := 2 * fastOnes params within + 2 * capacity +
  10 * (capacity - 1) + 2 * (capacity - 2)

lemma fastProgram_eventCost :
    (fastProgram params within).eventCost = (child params within).eventCost :=
  UnitaryCircuit.placeAt_eventCost _ _ _ _ (child params within)

lemma fastProgram_toffoli_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (fastProgram params within).eventCost =
      capacity + 10 * (capacity - 1) + 2 * (capacity - 2) := by
  rw [fastProgram_eventCost]
  exact TTK.Reflection.Controlled.program_toffoli_count (restEncoding capacity) capacity
    (fastConstant params within) (controlBit capacity (positive params within))
    (borrowedBit capacity) (control_borrowed_ne capacity (positive params within))

lemma fastProgram_cnot_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (fastProgram params within).eventCost = 2 * fastOnes params within + capacity := by
  rw [fastProgram_eventCost]
  exact TTK.Reflection.Controlled.program_cnot_count (restEncoding capacity) capacity
    (fastConstant params within) (controlBit capacity (positive params within))
    (borrowedBit capacity) (control_borrowed_ne capacity (positive params within))

lemma fastProgram_x_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (fastProgram params within).eventCost = 0 := by
  rw [fastProgram_eventCost]
  exact TTK.Reflection.Controlled.program_x_count (restEncoding capacity) capacity
    (fastConstant params within) (controlBit capacity (positive params within))
    (borrowedBit capacity) (control_borrowed_ne capacity (positive params within))

lemma fastProgram_evaluatedEventDepth
    (duration : Resource.Event (.quantum AlgorithmGate.model .empty) → Nat) :
    (fastProgram params within).evaluatedEventDepth duration =
      (child params within).evaluatedEventDepth duration :=
  (layout capacity).place_evaluatedEventDepth _ duration

lemma fastProgram_quantumTime :
    (fastProgram params within).evaluatedEventDepth Resource.Event.quantumDuration =
      fastTime params within := by
  rw [fastProgram_evaluatedEventDepth]
  exact TTK.Reflection.Controlled.program_quantumTime (restEncoding capacity) capacity
    (fastConstant params within) (controlBit capacity (positive params within))
    (borrowedBit capacity) (control_borrowed_ne capacity (positive params within))

/-- Both physical placements and every stored instruction are included. -/
lemma fastProgram_size :
    (fastProgram params within).size = 2 * fastTime params within + 3 := by
  let instructions := TTK.Reflection.Controlled.gates (restEncoding capacity) capacity
    (fastConstant params within) (controlBit capacity (positive params within))
    (borrowedBit capacity) (control_borrowed_ne capacity (positive params within))
  have elapsed := (fastProgram_evaluatedEventDepth params within
    Resource.Event.quantumDuration).symm.trans (fastProgram_quantumTime params within)
  have depth : (child params within).evaluatedEventDepth Resource.Event.quantumDuration =
      instructions.length :=
    GateSpec.programList_quantumTime (QubitLayout.canonical _) .empty instructions
  have words := depth.symm.trans elapsed
  have stored : (child params within).size = 2 * fastTime params within + 1 :=
    (GateSpec.gateSpec_programList_size (QubitLayout.canonical _) .empty instructions).trans
      (congrArg (fun length : Nat => 2 * length + 1) words)
  have placed : (fastPointProgram params within).size = 1 + (child params within).size :=
    FullPlacement.place_size (layout capacity) (child params within)
  have window : (fastProgram params within).size = 1 + (fastPointProgram params within).size :=
    UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size
      (prefixWidth := (Frame.encoding capacity).width)
      (Call.Phase.Window.suffixEncoding capacity).width (fastPointProgram params within)
  rw [window, placed, stored]
  omega

end
end Reflection.Sparse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
