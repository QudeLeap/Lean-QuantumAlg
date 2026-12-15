/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.Controlled.Choice
import all QuantumAlg.Components.Encoded.BitGates.Word.CopyValue

/-!
# Complete-width native word copy on the false coherent selector

The original two physical X masks surround the actual controlled word copy.
Both complete words, the coherent selector and the arbitrary borrowed work
remain represented. Copy width is independent of an arithmetic field width.
-/

namespace QuantumAlg.EncodedBit.Word.NegativeCopy

noncomputable section

open GateSpec

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}

/-- Actual physical copy ports and the exclusions required by native lowering. -/
structure Layout (encoding : BinaryLabelEncoding Data) (width : Nat) where
  /-- Complete source word, including every selected high bit. -/
  source : Word encoding width
  /-- Complete destination word in the same physical register. -/
  target : Word encoding width
  /-- Retained quantum selector; the copy executes when it is false. -/
  control : EncodedBit encoding
  /-- Arbitrary borrowed bit restored by the actual controlled instructions. -/
  work : EncodedBit encoding
  /-- Different positions of the target refer to different physical systems. -/
  targetDistinct : Function.Injective (fun index => (target.bit index).wire)
  /-- The complete source and destination are physically disjoint. -/
  sourceTarget : ∀ first second, (source.bit first).wire ≠ (target.bit second).wire
  /-- The selector is outside the complete source. -/
  controlSource : ∀ index, control.wire ≠ (source.bit index).wire
  /-- The selector is outside the complete destination. -/
  controlTarget : ∀ index, control.wire ≠ (target.bit index).wire
  /-- Borrowed work is outside the complete source. -/
  workSource : ∀ index, work.wire ≠ (source.bit index).wire
  /-- Borrowed work is outside the complete destination. -/
  workTarget : ∀ index, work.wire ≠ (target.bit index).wire
  /-- The coherent selector and borrowed work are distinct systems. -/
  controlWork : control.wire ≠ work.wire

variable (ports : Layout encoding width)

/-- The unchanged literal source-to-target CNOT word. -/
def copyGates : List (GateSpec encoding) :=
  ports.source.xorIntoGates ports.target (fun index => ports.sourceTarget index index)

private lemma copy_control (gate : GateSpec encoding) (present : gate ∈ copyGates ports) :
    bitDisjoint ports.control gate := by
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp present
  exact ⟨(ports.controlSource index).symm, (ports.controlTarget index).symm⟩

private lemma copy_work (gate : GateSpec encoding) (present : gate ∈ copyGates ports) :
    bitDisjoint ports.work gate := by
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp present
  exact ⟨(ports.workSource index).symm, (ports.workTarget index).symm⟩

/-- Two actual X masks and the original controlled copy, with no additional allocation. -/
def gates : List (GateSpec encoding) :=
  choiceGates ports.control ports.work (copyGates ports) []
    (copy_control ports) (copy_work ports) (by simp) (by simp) ports.controlWork

/-- Complete-label action of precisely the emitted native word. -/
def step : Data → Data := stepList (gates ports)

lemma step_choice (state : Data) :
    step ports state = if ports.control.get state then state else
      ports.source.xorIntoStep ports.target
        (fun index => ports.sourceTarget index index) state := by
  exact choiceGates_step ports.control ports.work (copyGates ports) []
    (copy_control ports) (copy_work ports) (by simp) (by simp) ports.controlWork state

/-- Compile the same literal native instructions on the supplied full physical layout. -/
def program (physical : QubitLayout encoding.width) :
    UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum :=
  programList physical .empty (gates ports)

/-- The native copy has exact phase on every complete encoded input label. -/
lemma realizes (physical : QubitLayout encoding.width)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes encoding (program ports physical) environment (step ports) :=
  realizesList physical .empty (gates ports) environment

/-- No premise on source, target or borrowed work is needed on the disabled-copy sector. -/
lemma step_active (state : Data) (selected : ports.control.get state = true) :
    step ports state = state := by
  rw [step_choice, selected]
  rfl

/-- The false quantum selector copies every selected physical word bit. -/
lemma step_inactive (state : Data) (selected : ports.control.get state = false) :
    step ports state =
      ports.source.xorIntoStep ports.target
        (fun index => ports.sourceTarget index index) state := by
  rw [step_choice, selected]
  rfl

/-- Every bit outside the destination is retained, including both controls and dirty work. -/
lemma step_observed (state : Data) (observed : EncodedBit encoding)
    (outside : ∀ index, (ports.target.bit index).wire ≠ observed.wire) :
    observed.get (step ports state) = observed.get state := by
  rw [step_choice]
  split
  · rfl
  · exact xorIntoStep_get_observed_of_target_ne ports.source ports.target
      (fun index => ports.sourceTarget index index) observed outside state

/-- Complete target readout distinguishes the active identity from the actual full-word XOR. -/
lemma step_target (state : Data) (index : Fin width) :
    (ports.target.bit index).get (step ports state) =
      if ports.control.get state then (ports.target.bit index).get state else
        (ports.target.bit index).get state ^^ (ports.source.bit index).get state := by
  rw [step_choice]
  split
  · rfl
  · exact xorIntoStep_get_target ports.source ports.target
      (fun bit => ports.sourceTarget bit bit) index
      (fun other different same => different (ports.targetDistinct same))
      (fun other => (ports.sourceTarget index other).symm) state

/-- A clean complete destination receives the complete source on the false-selector branch. -/
lemma step_read_clean (read : Data → Fin (2 ^ width))
    (reads : ∀ index state, (ports.target.bit index).get state =
      (read state).val.testBit index.val)
    (state : Data) (value : Fin (2 ^ width))
    (clean : read state = 0) (selected : ports.control.get state = false)
    (source : ∀ index, (ports.source.bit index).get state = value.val.testBit index.val) :
    read (step ports state) = value := by
  rw [step_inactive ports state selected]
  exact xorIntoStep_readWord_of_clean ports.source ports.target
    (fun index => ports.sourceTarget index index) read reads
    (fun left right different same => different (ports.targetDistinct same))
    (fun first second => (ports.sourceTarget first second).symm) state value clean source

end

end QuantumAlg.EncodedBit.Word.NegativeCopy
