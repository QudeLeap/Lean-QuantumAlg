/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Swap.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Components.Encoded.BitGates.Word.Swap.Parallel.NativeWord

/-!
# The same complete-capacity swap retains the entire actual window bank

The original address and every actual selector-deficit system remain in the
same ambient. Additional runtime backend workspace must be retained by its
own certified enclosing placement; no smaller-frame count hides that bank.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Swap

noncomputable section

/-- Lift the same original A/Y frame to the complete actual address/selector bank. -/
def windowFrame (capacity : Nat) :
    EncodedBit.Word.ParallelSwap.Frame (Window.encoding capacity) capacity :=
  (frame capacity).appendRight (.prod Window.addressEncoding (Window.extraEncoding capacity))

/-- The same three real parallel layers now execute in the entire actual window ambient. -/
def windowProgram (capacity : Nat) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum :=
  (windowFrame capacity).program (QubitLayout.canonical _) .empty

/-- The actual full-window action, with all address and deficit values still represented. -/
def windowStep (capacity : Nat) : Window.Raw capacity → Window.Raw capacity :=
  (windowFrame capacity).step

lemma window_realizes (capacity : Nat) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (Window.encoding capacity) (windowProgram capacity) environment
      (windowStep capacity) :=
  (windowFrame capacity).program_realizes (QubitLayout.canonical _) .empty environment

/-- The entire supplied suffix survives actual execution, independently of its values. -/
lemma windowStep_eq (capacity : Nat) (state : Window.Raw capacity) :
    windowStep capacity state = (step capacity state.1, state.2) :=
  (frame capacity).appendRight_step
    (.prod Window.addressEncoding (Window.extraEncoding capacity)) state

/-- All physical occurrences and their source order remain after retaining the whole bank. -/
lemma windowProgram_nativeWord (capacity : Nat) :
    (windowProgram capacity).nativeWord = (program capacity).nativeWord :=
  (frame capacity).appendRight_program_nativeWord
    (.prod Window.addressEncoding (Window.extraEncoding capacity)) .empty

lemma windowProgram_cnot_count (capacity : Nat) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (windowProgram capacity).eventCost = 3 * capacity :=
  (windowFrame capacity).program_cnot_count (QubitLayout.canonical _) .empty

lemma windowProgram_quantumTime (capacity : Nat) :
    (windowProgram capacity).evaluatedEventDepth Resource.Event.quantumDuration =
      if capacity = 0 then 0 else 3 :=
  (windowFrame capacity).program_quantumTime (QubitLayout.canonical _) .empty

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Swap
