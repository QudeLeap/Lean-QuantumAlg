/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.Word.Swap.Parallel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports
import all QuantumAlg.Util.Nat.FixedWidth

/-!
# Complete numerical A/Y exchange in the original three physical CNOT layers

All capacity bits are present, including arbitrary high bits above the field
width. The existing ParallelSwap.Frame supplies the original physical layer
construction. Every other original bit is retained with no cleanliness,
Canonical or selector promise. Enclosing address/backend systems must remain
in their actual paid ambient; this point-frame body does not allocate them.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Swap

noncomputable section

open QuantumAlg.EncodedBit

/-- Complete original Work1 and Y numerical words with certified distinct physical systems. -/
def frame (capacity : Nat) : Word.ParallelSwap.Frame (Frame.encoding capacity) capacity where
  left := ⟨Frame.work1Bit capacity⟩
  right := ⟨Frame.numeratorBit capacity⟩
  leftDistinct := WordPort.bit_index_injective capacity .work1
  rightDistinct := WordPort.bit_index_injective capacity .numerator
  cross := WordPort.bit_ports_disjoint capacity .work1 .numerator (by decide)

/-- The exact three parallel CNOT layers on the original complete point register. -/
def program (capacity : Nat) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum :=
  (frame capacity).program (QubitLayout.canonical _) .empty

/-- Complete-label action of the same three actual native layers. -/
def step (capacity : Nat) : Frame.Raw capacity → Frame.Raw capacity :=
  (frame capacity).step

lemma realizes (capacity : Nat) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (Frame.encoding capacity) (program capacity) environment
      (step capacity) :=
  (frame capacity).program_realizes (QubitLayout.canonical _) .empty environment

/-- Every complete numerical A bit receives the corresponding original Y bit. -/
lemma step_work1 (capacity : Nat) (state : Frame.Raw capacity) :
    Frame.work1 (step capacity state) = Frame.numerator state := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  exact (Frame.work1Bit_get capacity index _).symm.trans
    (((frame capacity).step_left index state).trans (Frame.numeratorBit_get capacity index state))

/-- Every complete numerical Y bit receives the corresponding original A bit. -/
lemma step_numerator (capacity : Nat) (state : Frame.Raw capacity) :
    Frame.numerator (step capacity state) = Frame.work1 state := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  exact (Frame.numeratorBit_get capacity index _).symm.trans
    (((frame capacity).step_right index state).trans (Frame.work1Bit_get capacity index state))

/-- All real positions outside both complete payloads are retained on arbitrary input labels. -/
lemma step_other (capacity : Nat) (state : Frame.Raw capacity)
    (observed : EncodedBit (Frame.encoding capacity))
    (outsideA : ∀ index, (Frame.work1Bit capacity index).wire ≠ observed.wire)
    (outsideY : ∀ index, (Frame.numeratorBit capacity index).wire ≠ observed.wire) :
    observed.get (step capacity state) = observed.get state :=
  (frame capacity).step_other observed outsideA outsideY state

/-- Actual complete saved-A and reset-Y readouts recover arbitrary original full Y and clear A. -/
lemma after_saved_reset (capacity : Nat) (state : Frame.Raw capacity)
    (originalY : Fin (2 ^ capacity)) (saved : Frame.work1 state = originalY)
    (reset : Frame.numerator state = 0) :
    Frame.work1 (step capacity state) = 0 ∧
      Frame.numerator (step capacity state) = originalY :=
  ⟨(step_work1 capacity state).trans reset, (step_numerator capacity state).trans saved⟩

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Swap
