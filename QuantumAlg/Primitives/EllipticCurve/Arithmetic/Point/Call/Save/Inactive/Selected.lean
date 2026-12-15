/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports
import all QuantumAlg.Components.Encoded.BitGates.Word.NegativeCopy.Resources

/-!
# Complete-capacity inactive save with a physically supplied coherent selector

The same original negative-copy word accepts a selector outside all full Y/A
positions and the original borrowed latch. No value equality with N is assumed.
The borrowed latch may be dirty and is restored; both literal outer X masks and
every native instruction remain paid, including at zero copy capacity.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Save.Inactive

namespace Selected

noncomputable section

open EncodedBit

/-- Actual selector geometry for the existing complete Y-to-A negative copy. -/
structure Selector (capacity : Nat) where
  bit : EncodedBit (Frame.encoding capacity)
  outsideSource : ∀ index : Fin capacity,
    bit.wire ≠ (Frame.numeratorBit capacity index).wire
  outsideTarget : ∀ index : Fin capacity,
    bit.wire ≠ (Frame.work1Bit capacity index).wire
  outsideLatch : bit.wire ≠ (Frame.latchBit capacity).wire

private lemma latch_word_ne (capacity : Nat) (port : WordPort) (index : Fin capacity) :
    (Frame.latchBit capacity).wire ≠ (port.bit capacity index).wire :=
  (word_flag_disjoint capacity port index ⟨1, by decide⟩).symm

variable {capacity : Nat} (selector : Selector capacity)

/-- The original full physical words and borrowed latch, with only the selector supplied. -/
def layout : Word.NegativeCopy.Layout (Frame.encoding capacity) capacity where
  source := ⟨WordPort.numerator.bit capacity⟩
  target := ⟨WordPort.work1.bit capacity⟩
  control := selector.bit
  work := Frame.latchBit capacity
  targetDistinct := WordPort.bit_index_injective capacity .work1
  sourceTarget := WordPort.bit_ports_disjoint capacity .numerator .work1 (by decide)
  controlSource := selector.outsideSource
  controlTarget := selector.outsideTarget
  workSource := latch_word_ne capacity .numerator
  workTarget := latch_word_ne capacity .work1
  controlWork := selector.outsideLatch

def program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum :=
  Word.NegativeCopy.program (layout selector) (QubitLayout.canonical _)

def step : Frame.Raw capacity → Frame.Raw capacity := Word.NegativeCopy.step (layout selector)

lemma program_realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (Frame.encoding capacity) (program selector) environment
      (step selector) :=
  Word.NegativeCopy.realizes (layout selector) (QubitLayout.canonical _) environment

/-- True selector is exact identity on arbitrary full input and borrowed work. -/
lemma step_active (state : Frame.Raw capacity) (active : selector.bit.get state = true) :
    step selector state = state :=
  Word.NegativeCopy.step_active (layout selector) state active

/-- False selector saves every original Y bit into the real clean complete A word. -/
lemma step_saved_numerator (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (inactive : selector.bit.get state = false) :
    Frame.work1 (step selector state) = Frame.numerator state :=
  Word.NegativeCopy.step_read_clean (layout selector) Frame.work1
    (Frame.work1Bit_get capacity) state (Frame.numerator state) clean inactive
    (fun index => Frame.numeratorBit_get capacity index state)

/-- Every original bit outside A survives, including all high Y bits and dirty latch. -/
lemma step_retained (state : Frame.Raw capacity)
    (observed : EncodedBit (Frame.encoding capacity))
    (outside : ∀ index, (Frame.work1Bit capacity index).wire ≠ observed.wire) :
    observed.get (step selector state) = observed.get state :=
  Word.NegativeCopy.step_observed (layout selector) state observed outside

lemma step_selector (state : Frame.Raw capacity) :
    selector.bit.get (step selector state) = selector.bit.get state :=
  step_retained selector state selector.bit (fun index => (selector.outsideTarget index).symm)

lemma step_latch (state : Frame.Raw capacity) :
    (Frame.latchBit capacity).get (step selector state) = (Frame.latchBit capacity).get state :=
  step_retained selector state (Frame.latchBit capacity)
    (fun index => (latch_word_ne capacity .work1 index).symm)

lemma program_toffoli_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (program selector).eventCost = capacity :=
  Word.NegativeCopy.program_toffoli_count (layout selector) (QubitLayout.canonical _)

lemma program_cnot_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (program selector).eventCost = 0 :=
  Word.NegativeCopy.program_cnot_count (layout selector) (QubitLayout.canonical _)

lemma program_x_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (program selector).eventCost = 2 :=
  Word.NegativeCopy.program_x_count (layout selector) (QubitLayout.canonical _)

lemma program_quantumTime :
    (program selector).evaluatedEventDepth Resource.Event.quantumDuration = capacity + 2 :=
  Word.NegativeCopy.program_quantumTime (layout selector) (QubitLayout.canonical _)

end

end Selected

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Save.Inactive
