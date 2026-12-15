/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.Word.Controlled.Nonzero
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Unlookup
import all QuantumAlg.Util.Nat.FixedWidth

/-!
# Full-capacity genuine normal selection on the existing window bank

The digit enable controls the nonzero test of every physical X payload bit.
The output is the original N system and the borrowed work is the other stream
top W, with no cleanliness requirement. All history, tail, address and selector
deficit positions remain in the existing encoding. The inverse clears N only
when its actual input carries the matching original predicate.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Chain.Normal

noncomputable section

open EncodedBit

/-- One native construction shared by concrete full-bank port instances. -/
def programAt {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
    (ports : Word.OneDirtyLayout (encoding := encoding) width) (flag : EncodedBit encoding)
    (sources : ∀ index, flag.wire ≠ (ports.source.bit index).wire)
    (output : flag.wire ≠ ports.output.wire) (work : flag.wire ≠ ports.work.wire) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical encoding.width).toQuantum :=
  GateSpec.programList (QubitLayout.canonical _) .empty
    (ports.controlledNonzeroGates flag sources output work)

/-- The literal reversed native sequence uses the same physical ports. -/
def inverseProgramAt {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
    (ports : Word.OneDirtyLayout (encoding := encoding) width) (flag : EncodedBit encoding)
    (sources : ∀ index, flag.wire ≠ (ports.source.bit index).wire)
    (output : flag.wire ≠ ports.output.wire) (work : flag.wire ≠ ports.work.wire) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical encoding.width).toQuantum :=
  GateSpec.programList (QubitLayout.canonical _) .empty
    (ports.controlledNonzeroGates flag sources output work).reverse

section Ports

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  (ports : Word.OneDirtyLayout (encoding := encoding) width) (flag : EncodedBit encoding)
  (sources : ∀ index, flag.wire ≠ (ports.source.bit index).wire)
  (output : flag.wire ≠ ports.output.wire) (work : flag.wire ≠ ports.work.wire)

/-- The common native construction acts on every complete label, including dirty work. -/
lemma programAt_realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes encoding (programAt ports flag sources output work) environment
      (ports.controlledNonzeroStep flag) :=
  ports.controlledNonzeroGates_realizes flag sources output work
    (QubitLayout.canonical _) .empty environment

lemma inverseProgramAt_realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes encoding (inverseProgramAt ports flag sources output work) environment
      (ports.controlledNonzeroStep flag) :=
  ports.controlledNonzeroGates_reverse_realizes flag sources output work
    (QubitLayout.canonical _) .empty environment

/-- Native coordinates are proved before choosing the encoding or physical capacity. -/
lemma programAt_native_counts (positive : 1 ≤ width) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
        (programAt ports flag sources output work).eventCost =
          Word.OneDirtyLayout.gateCount (width + 1) ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
        (programAt ports flag sources output work).eventCost = 1 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
        (programAt ports flag sources output work).eventCost = 2 * width := by
  have actual := ports.controlledNonzeroGates_native_counts flag sources output work positive
  simpa only [programAt, GateSpec.programList_toffoli_count_eq_sum,
    GateSpec.programList_cnot_count_eq_sum, GateSpec.programList_x_count_eq_sum] using actual

lemma inverseProgramAt_count (focus : Resource.Event (.quantum AlgorithmGate.model .empty)) :
    ResourcePool.count focus (inverseProgramAt ports flag sources output work).eventCost =
      ResourcePool.count focus (programAt ports flag sources output work).eventCost := by
  simp only [inverseProgramAt, programAt, GateSpec.programList_eventCost,
    ResourcePool.count_ofList, List.map_reverse, List.count_reverse]

lemma programAt_quantumTime :
    (programAt ports flag sources output work).evaluatedEventDepth Resource.Event.quantumDuration =
      2 * width + Word.OneDirtyLayout.gateCount (width + 1) + 1 := by
  rw [programAt, GateSpec.programList_quantumTime]
  exact ports.controlledNonzeroGates_length flag sources output work

lemma inverseProgramAt_quantumTime :
    (inverseProgramAt ports flag sources output work).evaluatedEventDepth
        Resource.Event.quantumDuration =
      2 * width + Word.OneDirtyLayout.gateCount (width + 1) + 1 := by
  rw [inverseProgramAt, GateSpec.programList_quantumTime, List.length_reverse]
  exact ports.controlledNonzeroGates_length flag sources output work

end Ports

/-- The complete X payload, original N and arbitrary restored W. -/
def layout (capacity : Nat) :
    Word.OneDirtyLayout (encoding := Window.encoding capacity) capacity where
  source := Window.resultWord (Nat.le_refl capacity) .work2
  output := Window.Control.normalBit capacity
  work := Window.streamBit capacity 1
  source_injective := Window.resultWord_distinct (Nat.le_refl capacity) .work2
  source_output_ne := by
    intro index same
    have positions := congrArg Fin.val same
    rw [Window.resultWord_wire, Window.Control.normalBit_wire] at positions
    have scannedWidth := MAU.Inversion.SharedEEA.Scanned.encoding_width capacity
    have indexBound := index.isLt
    unfold NumberTheory.SharedEEA.ScanMetadata.poolWidth
      NumberTheory.SharedEEA.ScanMetadata.addressWidth at scannedWidth
    change capacity + 3 + index.val = _ at positions
    omega
  source_work_ne index := Window.resultWord_stream (Nat.le_refl capacity) .work2 index 1
  work_output_ne := by
    intro same
    have positions := congrArg Fin.val same
    rw [Window.streamBit_wire, Window.Control.normalBit_wire] at positions
    change (MAU.Inversion.SharedEEA.Scanned.encoding capacity).width + capacity + 2 =
      (MAU.Inversion.SharedEEA.Scanned.encoding capacity).width + capacity + 1 at positions
    omega

lemma flag_sources (capacity : Nat) (index : Fin capacity) :
    (Window.Enable.outputBit capacity).wire ≠ ((layout capacity).source.bit index).wire :=
  (Window.resultWord_pool (Nat.le_refl capacity) .work2 index ⟨1, by decide⟩).symm

lemma flag_output (capacity : Nat) :
    (Window.Enable.outputBit capacity).wire ≠ (layout capacity).output.wire :=
  Window.Control.flag_normal_ne capacity

lemma flag_work (capacity : Nat) :
    (Window.Enable.outputBit capacity).wire ≠ (layout capacity).work.wire :=
  Window.poolPrefixBit_stream_ne capacity ⟨1, by decide⟩ 1

def selected (capacity : Nat) (state : Window.Raw capacity) : Bool :=
  (layout capacity).controlledNonzero (Window.Enable.outputBit capacity) state

def step (capacity : Nat) : Window.Raw capacity → Window.Raw capacity :=
  (layout capacity).controlledNonzeroStep (Window.Enable.outputBit capacity)

def gates (capacity : Nat) : List (GateSpec (Window.encoding capacity)) :=
  (layout capacity).controlledNonzeroGates (Window.Enable.outputBit capacity)
    (flag_sources capacity) (flag_output capacity) (flag_work capacity)

def program (capacity : Nat) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum :=
  programAt (layout capacity) (Window.Enable.outputBit capacity)
    (flag_sources capacity) (flag_output capacity) (flag_work capacity)

def inverseProgram (capacity : Nat) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum :=
  inverseProgramAt (layout capacity) (Window.Enable.outputBit capacity)
    (flag_sources capacity) (flag_output capacity) (flag_work capacity)

lemma gates_step (capacity : Nat) (state : Window.Raw capacity) :
    GateSpec.stepList (gates capacity) state = step capacity state :=
  (layout capacity).controlledNonzeroGates_step (Window.Enable.outputBit capacity)
    (flag_sources capacity) (flag_output capacity) (flag_work capacity) state

lemma gates_reverse_step (capacity : Nat) (state : Window.Raw capacity) :
    GateSpec.stepList (gates capacity).reverse state = step capacity state :=
  (layout capacity).controlledNonzeroGates_reverse_step (Window.Enable.outputBit capacity)
    (flag_sources capacity) (flag_output capacity) (flag_work capacity) state

lemma step_step (capacity : Nat) (state : Window.Raw capacity) :
    step capacity (step capacity state) = state :=
  (layout capacity).controlledNonzeroStep_step (Window.Enable.outputBit capacity)
    (flag_output capacity) state

/-- The entire complement is unchanged, including every high payload and tail coordinate. -/
lemma step_other (capacity : Nat) (observed : EncodedBit (Window.encoding capacity))
    (outside : (Window.Control.normalBit capacity).wire ≠ observed.wire)
    (state : Window.Raw capacity) : observed.get (step capacity state) = observed.get state :=
  (layout capacity).controlledNonzeroStep_other (Window.Enable.outputBit capacity)
    observed outside state

lemma step_normal (capacity : Nat) (state : Window.Raw capacity) :
    (Window.Control.normalBit capacity).get (step capacity state) =
      ((Window.Control.normalBit capacity).get state ^^ selected capacity state) :=
  (layout capacity).controlledNonzeroStep_output (Window.Enable.outputBit capacity) state

lemma step_normal_of_zero (capacity : Nat) (state : Window.Raw capacity)
    (zero : (Window.Control.normalBit capacity).get state = false) :
    (Window.Control.normalBit capacity).get (step capacity state) = selected capacity state := by
  rw [step_normal, zero, Bool.false_xor]

lemma step_normal_of_match (capacity : Nat) (state : Window.Raw capacity)
    (matched : (Window.Control.normalBit capacity).get state = selected capacity state) :
    (Window.Control.normalBit capacity).get (step capacity state) = false := by
  rw [step_normal, matched, Bool.xor_self]

lemma step_work (capacity : Nat) (state : Window.Raw capacity) :
    (Window.streamBit capacity 1).get (step capacity state) =
      (Window.streamBit capacity 1).get state :=
  step_other capacity _ (layout capacity).work_output_ne.symm state

lemma step_flag (capacity : Nat) (state : Window.Raw capacity) :
    (Window.Enable.outputBit capacity).get (step capacity state) =
      (Window.Enable.outputBit capacity).get state :=
  step_other capacity _ (flag_output capacity).symm state

private lemma value_zero_iff {width : Nat} (value : Fin (2 ^ width)) :
    (∀ index : Fin width, value.val.testBit index.val = false) ↔
      value = ⟨0, Nat.two_pow_pos width⟩ := by
  constructor
  · intro zero
    apply Nat.FixedWidth.word_eq_of_testBit_eq
    intro index
    simpa only [Fin.val_zero, Nat.zero_testBit] using zero index
  · intro zero index
    rw [zero]
    simp only [Nat.zero_testBit]

/-- Selection tests the complete capacity word, without a high-zero or field-range premise. -/
lemma selected_value (capacity : Nat) (state : Window.Raw capacity) :
    selected capacity state = ((Window.Enable.outputBit capacity).get state &&
      !decide (Frame.work2 state.1 = (⟨0, Nat.two_pow_pos capacity⟩ : Fin (2 ^ capacity)))) := by
  have reads : (layout capacity).PatternMatches (fun _ => false) state ↔
      ∀ index : Fin capacity, (Frame.work2 state.1).val.testBit index.val = false := by
    apply forall_congr'
    intro index
    change ((Window.resultWord (Nat.le_refl capacity) .work2).bit index).get state = false ↔ _
    rw [Window.resultWord_get, WordPort.fieldValue_full]
    rfl
  change ((Window.Enable.outputBit capacity).get state &&
    !decide ((layout capacity).PatternMatches (fun _ => false) state)) = _
  apply congrArg (fun value : Bool => (Window.Enable.outputBit capacity).get state && !value)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact reads.trans (value_zero_iff (Frame.work2 state.1))

lemma program_realizes (capacity : Nat) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (Window.encoding capacity) (program capacity) environment
      (step capacity) :=
  programAt_realizes (layout capacity) (Window.Enable.outputBit capacity)
    (flag_sources capacity) (flag_output capacity) (flag_work capacity) environment

lemma inverseProgram_realizes (capacity : Nat) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (Window.encoding capacity) (inverseProgram capacity) environment
      (step capacity) :=
  inverseProgramAt_realizes (layout capacity) (Window.Enable.outputBit capacity)
    (flag_sources capacity) (flag_output capacity) (flag_work capacity) environment

/-- The complete ordered native event ledger is that of the actual emitted word. -/
lemma program_eventTrace (capacity : Nat) :
    (program capacity).eventTrace = (gates capacity).map (GateSpec.event .empty) :=
  GateSpec.programList_eventTrace _ _ _

lemma program_native_counts (capacity : Nat) (positive : 1 ≤ capacity) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
        (program capacity).eventCost = Word.OneDirtyLayout.gateCount (capacity + 1) ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
        (program capacity).eventCost = 1 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
        (program capacity).eventCost = 2 * capacity :=
  programAt_native_counts (layout capacity) (Window.Enable.outputBit capacity)
    (flag_sources capacity) (flag_output capacity) (flag_work capacity) positive

lemma inverseProgram_count (capacity : Nat)
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty)) :
    ResourcePool.count focus (inverseProgram capacity).eventCost =
      ResourcePool.count focus (program capacity).eventCost :=
  inverseProgramAt_count (layout capacity) (Window.Enable.outputBit capacity)
    (flag_sources capacity) (flag_output capacity) (flag_work capacity) focus

lemma program_quantumTime (capacity : Nat) :
    (program capacity).evaluatedEventDepth Resource.Event.quantumDuration =
      2 * capacity + Word.OneDirtyLayout.gateCount (capacity + 1) + 1 :=
  programAt_quantumTime (layout capacity) (Window.Enable.outputBit capacity)
    (flag_sources capacity) (flag_output capacity) (flag_work capacity)

lemma inverseProgram_quantumTime (capacity : Nat) :
    (inverseProgram capacity).evaluatedEventDepth Resource.Event.quantumDuration =
      2 * capacity + Word.OneDirtyLayout.gateCount (capacity + 1) + 1 :=
  inverseProgramAt_quantumTime (layout capacity) (Window.Enable.outputBit capacity)
    (flag_sources capacity) (flag_output capacity) (flag_work capacity)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Chain.Normal
