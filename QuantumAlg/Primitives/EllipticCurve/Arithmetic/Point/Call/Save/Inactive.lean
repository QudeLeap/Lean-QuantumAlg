/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports
import all QuantumAlg.Components.Encoded.BitGates.Word.NegativeCopy.Resources

/-!
# Complete-capacity inactive numerator save on the original point frame

The real normal selector and original latch select the same native negative
copy. Every capacity bit of Y is copied to clean A, including arbitrary high
bits above an independently chosen field width. Resetting the full Y word
therefore does not discard an unsaved high input bit in the inactive sector.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Save.Inactive

noncomputable section

open EncodedBit
open MAU.Inversion.SharedEEA

private lemma normal_word_ne (capacity : Nat) (port : WordPort) (index : Fin capacity) :
    (Frame.normalBit capacity).wire ≠ (port.bit capacity index).wire := by
  intro same
  have positions := congrArg Fin.val same
  rw [Frame.normalBit_wire, WordPort.bit_wire] at positions
  have bounded := index.isLt
  have scanWidth := Scanned.encoding_width capacity
  cases port <;> simp only [WordPort.physicalIndex] at positions <;> omega

private lemma latch_word_ne (capacity : Nat) (port : WordPort) (index : Fin capacity) :
    (Frame.latchBit capacity).wire ≠ (port.bit capacity index).wire :=
  (word_flag_disjoint capacity port index ⟨1, by decide⟩).symm

private lemma normal_latch_ne (capacity : Nat) :
    (Frame.normalBit capacity).wire ≠ (Frame.latchBit capacity).wire := by
  intro same
  have positions := congrArg Fin.val same
  rw [Frame.normalBit_wire, Frame.latchBit_wire] at positions
  have scanWidth := Scanned.encoding_width capacity
  have originalWidth := MAU.Inversion.SharedEEA.encoding_width capacity
  unfold NumberTheory.SharedEEA.ScanMetadata.poolWidth at scanWidth
  omega

/-- The exact original full Y/A payloads, true N selector and restored pool latch. -/
def layout (capacity : Nat) : Word.NegativeCopy.Layout (Frame.encoding capacity) capacity where
  source := ⟨WordPort.numerator.bit capacity⟩
  target := ⟨WordPort.work1.bit capacity⟩
  control := Frame.normalBit capacity
  work := Frame.latchBit capacity
  targetDistinct := WordPort.bit_index_injective capacity .work1
  sourceTarget := WordPort.bit_ports_disjoint capacity .numerator .work1 (by decide)
  controlSource := normal_word_ne capacity .numerator
  controlTarget := normal_word_ne capacity .work1
  workSource := latch_word_ne capacity .numerator
  workTarget := latch_word_ne capacity .work1
  controlWork := normal_latch_ne capacity

/-- The complete original point frame stays resident through this native save fragment. -/
def program (capacity : Nat) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum :=
  Word.NegativeCopy.program (layout capacity) (QubitLayout.canonical _)

/-- Full-label action of this exact native fragment. -/
def step (capacity : Nat) : Frame.Raw capacity → Frame.Raw capacity :=
  Word.NegativeCopy.step (layout capacity)

lemma program_realizes (capacity : Nat) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (Frame.encoding capacity) (program capacity) environment
      (step capacity) :=
  Word.NegativeCopy.realizes (layout capacity) (QubitLayout.canonical _) environment

/-- Enabled arithmetic keeps the complete current A unchanged without a clean-input premise. -/
lemma step_normal (capacity : Nat) (state : Frame.Raw capacity)
    (selected : (Frame.normalBit capacity).get state = true) : step capacity state = state :=
  Word.NegativeCopy.step_active (layout capacity) state selected

/-- An inactive call saves the entire original Y, without any high-zero assumption on it. -/
lemma step_saved_numerator (capacity : Nat) (state : Frame.Raw capacity)
    (clean : Frame.work1 state = 0)
    (selected : (Frame.normalBit capacity).get state = false) :
    Frame.work1 (step capacity state) = Frame.numerator state :=
  Word.NegativeCopy.step_read_clean (layout capacity) Frame.work1
    (Frame.work1Bit_get capacity) state (Frame.numerator state) clean selected
    (fun index => Frame.numeratorBit_get capacity index state)

/-- Every real non-A coordinate remains, including high Y, all old tails and all controls. -/
lemma step_retained (capacity : Nat) (state : Frame.Raw capacity)
    (observed : EncodedBit (Frame.encoding capacity))
    (outside : ∀ index, (Frame.work1Bit capacity index).wire ≠ observed.wire) :
    observed.get (step capacity state) = observed.get state :=
  Word.NegativeCopy.step_observed (layout capacity) state observed outside

lemma program_toffoli_count (capacity : Nat) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (program capacity).eventCost = capacity :=
  Word.NegativeCopy.program_toffoli_count (layout capacity) (QubitLayout.canonical _)

lemma program_cnot_count (capacity : Nat) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (program capacity).eventCost = 0 :=
  Word.NegativeCopy.program_cnot_count (layout capacity) (QubitLayout.canonical _)

lemma program_x_count (capacity : Nat) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (program capacity).eventCost = 2 :=
  Word.NegativeCopy.program_x_count (layout capacity) (QubitLayout.canonical _)

lemma program_quantumTime (capacity : Nat) :
    (program capacity).evaluatedEventDepth Resource.Event.quantumDuration = capacity + 2 :=
  Word.NegativeCopy.program_quantumTime (layout capacity) (QubitLayout.canonical _)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Save.Inactive
