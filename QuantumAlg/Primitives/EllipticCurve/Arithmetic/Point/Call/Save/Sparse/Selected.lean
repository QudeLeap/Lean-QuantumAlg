/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Clean
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Placement.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Save.Inactive.Selected
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Placement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Placement.Readout
import all QuantumAlg.Components.Encoded.BitGates.BitEquality

/-!
# One original sparse save under an actual supplied physical selector

The original sparse Horner body uses Work2 and the original quantum Y word,
then the same negative copy saves every capacity bit when the selector is false.
Only the true selector needs a canonical source. Full high A zero is derived from the
actual complete clean A input and the native body's retained high wires.
The three true arithmetic flag positions retain their original clean contract;
selected intrinsic EEA pool cleanliness does not replace that contract.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Save.Sparse

namespace Selected

noncomputable section

open QuantumAlg.EncodedBit

/-- Original Work2 is source, Work1 is target A, and complete Y supplies the multiplier. -/
def ports : PortAssignment where
  source := .work2
  target := .work1
  multiplier := .numerator
  source_target := by decide
  source_multiplier := by decide
  target_multiplier := by decide

/-- The three actual arithmetic pool positions used by the original sparse kernel. -/
def FlagsClean {capacity : Nat} (state : Frame.Raw capacity) : Prop :=
  ∀ index : Fin 3, (arithmeticFlag capacity index).get state = false

/-- The original physical selector seen through the actual retained-coordinate placement. -/
def savedControl {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (selector : Inactive.Selected.Selector capacity)
    (outside : selector.bit.wire ∉ Set.range (Placement.subsystem within ports).wires) :
    EncodedBit (Placement.restEncoding within ports) :=
  Placement.retainedPort within ports selector.bit outside

/-- The retained lens reads the same actual selector, on every complete raw label. -/
lemma savedControl_get {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (selector : Inactive.Selected.Selector capacity)
    (outside : selector.bit.wire ∉ Set.range (Placement.subsystem within ports).wires)
    (state : Frame.Raw capacity) :
    (savedControl within selector outside).get
      ((Placement.layout within ports).grouping state).2.2 = selector.bit.get state :=
  Placement.retainedPort_get within ports selector.bit outside state

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (selector : Inactive.Selected.Selector capacity)
  (outside : selector.bit.wire ∉ Set.range (Placement.subsystem within ports).wires)

/-- The original low-field source read from the complete physical second payload. -/
def source (state : Frame.Raw capacity) : Arithmetic.Sparse.Word params :=
  WordPort.work2.fieldValue (Arithmetic.Sparse.width params) state

/-- The original low-field multiplier read from the complete physical Y payload. -/
def multiplier (state : Frame.Raw capacity) : Arithmetic.Sparse.Word params :=
  WordPort.numerator.fieldValue (Arithmetic.Sparse.width params) state

/-- The original sparse clean-Horner body under the same supplied physical selector. -/
def horner : Native.SparseClean.Circuit capacity :=
  Native.SparseClean.program params within ports odd
    (savedControl within selector outside) .retained

/-- Full-label action of that same placed native Horner body. -/
def hornerStep : Frame.Raw capacity → Frame.Raw capacity :=
  Native.SparseClean.step params within ports odd (savedControl within selector outside) .retained

/-- Execute precisely Horner, then the existing complete-capacity false-selector copy. -/
def program : Native.SparseClean.Circuit capacity :=
  UnitaryCircuit.seq (horner params within odd selector outside)
    (Inactive.Selected.program selector)

/-- The exact complete-label composition of those same two actual native programs. -/
def step (state : Frame.Raw capacity) : Frame.Raw capacity :=
  Inactive.Selected.step selector (hornerStep params within odd selector outside state)

lemma realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (Frame.encoding capacity)
      (program params within odd selector outside) environment
      (step params within odd selector outside) :=
  UnitaryCircuit.Realizes.seq (firstStep := hornerStep params within odd selector outside)
    (secondStep := Inactive.Selected.step selector)
    (Native.SparseClean.realizes params within ports odd
      (savedControl within selector outside) .retained environment)
    (Inactive.Selected.program_realizes selector environment)

/-- Native serialization keeps Horner/copy chronology and every ordered physical argument. -/
lemma program_nativeWord : (program params within odd selector outside).nativeWord =
    (horner params within odd selector outside).nativeWord ++
      (Inactive.Selected.program selector).nativeWord := rfl

private lemma lowWord_zero (width capacity : Nat) :
    Frame.Field.lowWord width (0 : Fin (2 ^ capacity)) = 0 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  rw [Frame.Field.lowWord_testBit]
  simp only [Fin.val_zero, Nat.zero_testBit]

/-- Original complete A zero supplies low target zero; actual flag lenses supply the three flags. -/
lemma input_grouping (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state) :
    (Placement.layout within ports).grouping state =
      ((((source params state, Arithmetic.Sparse.Horner.zeroWord params), false),
        (false, false)), ((Placement.layout within ports).grouping state).2) := by
  have target := Placement.grouping_target within ports state
  change ((Placement.layout within ports).grouping state).1.1.1.2 =
    Frame.Field.lowWord (Arithmetic.Sparse.width params) (Frame.work1 state) at target
  rw [clean, lowWord_zero] at target
  have reduction := Placement.arithmeticFlagPort_get within ports ⟨0, by decide⟩ state
  have latch := Placement.arithmeticFlagPort_get within ports ⟨1, by decide⟩ state
  have lowering := Placement.arithmeticFlagPort_get within ports ⟨2, by decide⟩ state
  change ((Placement.layout within ports).grouping state).1.1.2 =
    (arithmeticFlag capacity ⟨0, by decide⟩).get state at reduction
  change ((Placement.layout within ports).grouping state).1.2.1 =
    (arithmeticFlag capacity ⟨1, by decide⟩).get state at latch
  change ((Placement.layout within ports).grouping state).1.2.2 =
    (arithmeticFlag capacity ⟨2, by decide⟩).get state at lowering
  rw [flags] at reduction latch lowering
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · exact Placement.grouping_source within ports state
        · exact target
      · exact reduction
    · exact Prod.ext latch lowering
  · rfl

private lemma multiplier_read (state : Frame.Raw capacity) :
    (Native.SparseClean.quantumMultiplier params within ports .retained).value
        (source params state) ((Placement.layout within ports).grouping state).2 =
      multiplier params state :=
  Placement.grouping_multiplier within ports state

private lemma control_read (state : Frame.Raw capacity) :
    (Native.SparseClean.outerBit params within ports (savedControl within selector outside)).get
        ((Placement.layout within ports).grouping state).2 =
      selector.bit.get state :=
  savedControl_get within selector outside state

/-- The true-selector product reads actual field values and retains the complete rest. -/
lemma horner_grouped_active (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : selector.bit.get state = true) :
    (Placement.layout within ports).grouping (hornerStep params within odd selector outside state) =
      ((((source params state, Arithmetic.Sparse.Horner.productWord params
        (source params state) (multiplier params state) true), false), (false, false)),
        ((Placement.layout within ports).grouping state).2) := by
  have actual := Native.SparseClean.grouped_product params within ports odd
    (savedControl within selector outside) .retained state (source params state) canonical
    ((Placement.layout within ports).grouping state).2
    (input_grouping params within state clean flags)
  rw [multiplier_read, control_read, selected] at actual
  exact actual

/-- False selector uses the original broad sparse inactive law, with no canonical-source premise. -/
lemma horner_inactive (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state) (disabled : selector.bit.get state = false) :
    hornerStep params within odd selector outside state = state := by
  apply Native.SparseClean.inactive params within ports odd
    (savedControl within selector outside) .retained state (source params state)
    ((Placement.layout within ports).grouping state).2
    (input_grouping params within state clean flags)
  exact (control_read params within selector outside state).trans disabled

/-- The actual supplied physical selector survives true-sector Horner execution. -/
lemma horner_control (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : selector.bit.get state = true) :
    selector.bit.get (hornerStep params within odd selector outside state) = true := by
  have grouped := horner_grouped_active params within odd selector outside
    state clean flags canonical selected
  have rest := congrArg (fun data : Placement.Data within ports => data.2.2) grouped
  calc
    _ = (savedControl within selector outside).get
        ((Placement.layout within ports).grouping
          (hornerStep params within odd selector outside state)).2.2 :=
      (savedControl_get within selector outside _).symm
    _ = (savedControl within selector outside).get
        ((Placement.layout within ports).grouping state).2.2 := congrArg _ rest
    _ = true := (savedControl_get within selector outside state).trans selected

/-- The true-selector copy fragment is exact identity on the complete already multiplied frame. -/
lemma step_active (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : selector.bit.get state = true) :
    step params within odd selector outside state =
      hornerStep params within odd selector outside state :=
  Inactive.Selected.step_active selector _
    (horner_control params within odd selector outside state clean flags canonical selected)

/-- False selector saves the entire original Y, including arbitrary capacity high bits. -/
lemma step_inactive_full (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state) (disabled : selector.bit.get state = false) :
    Frame.work1 (step params within odd selector outside state) = Frame.numerator state := by
  unfold step
  rw [horner_inactive params within odd selector outside state clean flags disabled]
  exact Inactive.Selected.step_saved_numerator selector state clean disabled

/-- The modular field product, interpreted in the larger real A word without adding a wire. -/
def extendedProduct (state : Frame.Raw capacity) : Fin (2 ^ capacity) :=
  ⟨(Arithmetic.Sparse.Horner.productWord params (source params state)
      (multiplier params state) true).val,
    (Arithmetic.Sparse.Horner.productWord params (source params state)
      (multiplier params state) true).isLt.trans_le (Nat.pow_le_pow_right (by decide) within)⟩

/-- Initial full A zero and actual retained high wires establish complete high A zero. -/
lemma horner_high_zero (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (index : Fin capacity) (above : Arithmetic.Sparse.width params ≤ index.val) :
    (Frame.work1 (hornerStep params within odd selector outside state)).val.testBit index.val =
      false := by
  have actual := Native.SparseClean.preserves_outside params within ports odd
    (savedControl within selector outside) .retained state (source params state) canonical
    ((Placement.layout within ports).grouping state).2
    (input_grouping params within state clean flags)
    (Frame.work1Bit capacity index) (Placement.high_payload_outside within ports .work1 index above)
  rw [Frame.work1Bit_get, Frame.work1Bit_get, clean] at actual
  exact actual.trans (Nat.zero_testBit index.val)

/-- Every actual capacity bit of true-sector A is the correct product zero extension. -/
lemma step_active_full (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : selector.bit.get state = true) :
    Frame.work1 (step params within odd selector outside state) =
      extendedProduct params within state := by
  rw [step_active params within odd selector outside state clean flags canonical selected]
  have grouped := horner_grouped_active params within odd selector outside
    state clean flags canonical selected
  have target := congrArg (fun data : Placement.Data within ports => data.1.1.1.2) grouped
  rw [Placement.grouping_target] at target
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  by_cases low : index.val < Arithmetic.Sparse.width params
  · have reading := congrArg (fun value : Arithmetic.Sparse.Word params =>
      value.val.testBit index.val) target
    exact (Frame.Field.lowWord_testBit (Arithmetic.Sparse.width params)
      (Frame.work1 (hornerStep params within odd selector outside state))
      ⟨index.val, low⟩).symm.trans reading
  · exact (horner_high_zero params within odd selector outside
      state clean flags canonical index (by omega)).trans
      (Nat.testBit_eq_false_of_lt ((Arithmetic.Sparse.Horner.productWord params
        (source params state) (multiplier params state) true).isLt.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- The actual selected product and real high-wire proof establish full-capacity Fits. -/
lemma step_active_canonical (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : selector.bit.get state = true) :
    (Frame.work1 (step params within odd selector outside state)).val <
      Arithmetic.Sparse.modulus params := by
  rw [step_active_full params within odd selector outside state clean flags canonical selected]
  exact Nat.mod_lt _ (Arithmetic.Sparse.modulus_positive params)

private lemma horner_source (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : selector.bit.get state = true) :
    ports.source.fieldValue (Arithmetic.Sparse.width params)
        (hornerStep params within odd selector outside state) =
      ports.source.fieldValue (Arithmetic.Sparse.width params) state :=
  (Placement.grouping_source within ports _).symm.trans
    (congrArg (fun data : Placement.Data within ports => data.1.1.1.1)
      (horner_grouped_active params within odd selector outside
        state clean flags canonical selected))

private lemma horner_multiplier (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : selector.bit.get state = true) :
    ports.multiplier.fieldValue (Arithmetic.Sparse.width params)
        (hornerStep params within odd selector outside state) =
      ports.multiplier.fieldValue (Arithmetic.Sparse.width params) state :=
  (Placement.grouping_multiplier within ports _).symm.trans
    ((congrArg (fun data : Placement.Data within ports => data.2.1)
      (horner_grouped_active params within odd selector outside
        state clean flags canonical selected)).trans
        (Placement.grouping_multiplier within ports state))

private lemma horner_flags (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : selector.bit.get state = true) :
    FlagsClean (hornerStep params within odd selector outside state) := by
  have grouped := horner_grouped_active params within odd selector outside
    state clean flags canonical selected
  intro index
  have actual := Placement.arithmeticFlagPort_get within ports index
    (hornerStep params within odd selector outside state)
  fin_cases index
  · exact actual.symm.trans
      (congrArg (fun data : Placement.Data within ports => data.1.1.2) grouped)
  · exact actual.symm.trans
      (congrArg (fun data : Placement.Data within ports => data.1.2.1) grouped)
  · exact actual.symm.trans
      (congrArg (fun data : Placement.Data within ports => data.1.2.2) grouped)

/-- Every physical non-A system, selected or outside the prefix, survives true-selector Horner. -/
lemma horner_other (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : selector.bit.get state = true)
    (observed : EncodedBit (Frame.encoding capacity))
    (outsideA : ∀ index, (Frame.work1Bit capacity index).wire ≠ observed.wire) :
    observed.get (hornerStep params within odd selector outside state) = observed.get state := by
  classical
  by_cases observedOutside : observed.wire ∉ Set.range (Placement.subsystem within ports).wires
  · exact Native.SparseClean.preserves_outside params within ports odd
      (savedControl within selector outside) .retained state (source params state) canonical
      ((Placement.layout within ports).grouping state).2
      (input_grouping params within state clean flags) observed observedOutside
  · obtain ⟨index, same⟩ := Classical.not_not.mp observedOutside
    change Placement.pickPosition within ports
      (Placement.prefixPicks (Arithmetic.Sparse.width params) index) = observed.wire at same
    generalize Placement.prefixPicks (Arithmetic.Sparse.width params) index = picked at same
    rcases picked with ((sourceIndex | targetIndex) | flag) | multiplierIndex
    · change (ports.source.fieldBit within sourceIndex.rev).wire = observed.wire at same
      rw [← EncodedBit.eq_of_wire_eq _ observed same, WordPort.fieldBit_get,
        horner_source params within odd selector outside state clean flags canonical selected,
        ← WordPort.fieldBit_get]
    · change (ports.target.fieldBit within targetIndex.rev).wire = observed.wire at same
      exact False.elim (outsideA (Frame.Field.index within targetIndex.rev) same)
    · change (arithmeticFlag capacity flag).wire = observed.wire at same
      rw [← EncodedBit.eq_of_wire_eq _ observed same]
      exact (horner_flags params within odd selector outside
        state clean flags canonical selected flag).trans
        (flags flag).symm
    · change (ports.multiplier.fieldBit within multiplierIndex.rev).wire = observed.wire at same
      rw [← EncodedBit.eq_of_wire_eq _ observed same, WordPort.fieldBit_get,
        horner_multiplier params within odd selector outside state clean flags canonical selected,
        ← WordPort.fieldBit_get]

/-- The full save retains every non-A wire; only the true sector requires Canonical. -/
lemma step_other (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : selector.bit.get state = true →
      Arithmetic.Sparse.Canonical params (source params state))
    (observed : EncodedBit (Frame.encoding capacity))
    (outsideA : ∀ index, (Frame.work1Bit capacity index).wire ≠ observed.wire) :
    observed.get (step params within odd selector outside state) = observed.get state := by
  by_cases selected : selector.bit.get state = true
  · rw [step_active params within odd selector outside
      state clean flags (canonical selected) selected]
    exact horner_other params within odd selector outside
      state clean flags (canonical selected) selected observed
      outsideA
  · have disabled : selector.bit.get state = false := by
      cases value : selector.bit.get state with
      | false => rfl
      | true => exact False.elim (selected value)
    unfold step
    rw [horner_inactive params within odd selector outside state clean flags disabled]
    exact Inactive.Selected.step_retained selector state observed outsideA

end

end Selected

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Save.Sparse
