/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Clean
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Placement.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Save.Inactive
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Placement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Placement.Readout
import all QuantumAlg.Components.Encoded.BitGates.BitEquality

/-!
# Actual sparse product save followed by the full-capacity inactive copy

The original sparse Horner body uses Work2 and the original quantum Y word,
then the existing negative copy saves every capacity bit when N is false.
Only N=true needs a canonical source. Full high A zero is derived from the
actual complete clean A input and the native body's retained high wires.
The three true arithmetic flag positions retain their original clean contract;
selected intrinsic EEA pool cleanliness does not replace that contract.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Save.Sparse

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

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)

/-- The original low-field source read from the complete physical second payload. -/
def source (state : Frame.Raw capacity) : Arithmetic.Sparse.Word params :=
  WordPort.work2.fieldValue (Arithmetic.Sparse.width params) state

/-- The original low-field multiplier read from the complete physical Y payload. -/
def multiplier (state : Frame.Raw capacity) : Arithmetic.Sparse.Word params :=
  WordPort.numerator.fieldValue (Arithmetic.Sparse.width params) state

/-- The actual original sparse clean-Horner body, controlled by the retained original N wire. -/
def horner : Native.SparseClean.Circuit capacity :=
  Native.SparseClean.program params within ports odd (Placement.savedNormal within ports) .retained

/-- Full-label action of that same placed native Horner body. -/
def hornerStep : Frame.Raw capacity → Frame.Raw capacity :=
  Native.SparseClean.step params within ports odd (Placement.savedNormal within ports) .retained

/-- Execute precisely Horner, then the existing complete-capacity false-N copy. -/
def program : Native.SparseClean.Circuit capacity :=
  UnitaryCircuit.seq (horner params within odd) (Inactive.program capacity)

/-- The exact complete-label composition of those same two actual native programs. -/
def step (state : Frame.Raw capacity) : Frame.Raw capacity :=
  Inactive.step capacity (hornerStep params within odd state)

lemma realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (Frame.encoding capacity) (program params within odd) environment
      (step params within odd) :=
  UnitaryCircuit.Realizes.seq (firstStep := hornerStep params within odd)
    (secondStep := Inactive.step capacity)
    (Native.SparseClean.realizes params within ports odd
      (Placement.savedNormal within ports) .retained environment)
    (Inactive.program_realizes capacity environment)

/-- Native serialization keeps Horner/copy chronology and every ordered physical argument. -/
lemma program_nativeWord : (program params within odd).nativeWord =
    (horner params within odd).nativeWord ++ (Inactive.program capacity).nativeWord := rfl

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

private lemma normal_read (state : Frame.Raw capacity) :
    (Native.SparseClean.outerBit params within ports (Placement.savedNormal within ports)).get
        ((Placement.layout within ports).grouping state).2 =
      (Frame.normalBit capacity).get state :=
  Placement.savedNormal_get within ports state

/-- The true-N product uses the actual low source/multiplier and retains the complete rest. -/
lemma horner_grouped_active (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : (Frame.normalBit capacity).get state = true) :
    (Placement.layout within ports).grouping (hornerStep params within odd state) =
      ((((source params state, Arithmetic.Sparse.Horner.productWord params
        (source params state) (multiplier params state) true), false), (false, false)),
        ((Placement.layout within ports).grouping state).2) := by
  have actual := Native.SparseClean.grouped_product params within ports odd
    (Placement.savedNormal within ports) .retained state (source params state) canonical
    ((Placement.layout within ports).grouping state).2
    (input_grouping params within state clean flags)
  rw [multiplier_read, normal_read, selected] at actual
  exact actual

/-- False N uses the original broad sparse inactive law, with no canonical-source premise. -/
lemma horner_inactive (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state) (disabled : (Frame.normalBit capacity).get state = false) :
    hornerStep params within odd state = state := by
  apply Native.SparseClean.inactive params within ports odd
    (Placement.savedNormal within ports) .retained state (source params state)
    ((Placement.layout within ports).grouping state).2
    (input_grouping params within state clean flags)
  exact (normal_read params within state).trans disabled

/-- The true original N bit is retained through the actual true-N Horner execution. -/
lemma horner_normal (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : (Frame.normalBit capacity).get state = true) :
    (Frame.normalBit capacity).get (hornerStep params within odd state) = true := by
  have grouped := horner_grouped_active params within odd state clean flags canonical selected
  have rest := congrArg (fun data : Placement.Data within ports => data.2.2) grouped
  calc
    _ = (Placement.savedNormal within ports).get
        ((Placement.layout within ports).grouping (hornerStep params within odd state)).2.2 :=
      (Placement.savedNormal_get within ports _).symm
    _ = (Placement.savedNormal within ports).get
        ((Placement.layout within ports).grouping state).2.2 := congrArg _ rest
    _ = true := (Placement.savedNormal_get within ports state).trans selected

/-- The true-N copy fragment is exact identity on the complete already multiplied frame. -/
lemma step_active (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : (Frame.normalBit capacity).get state = true) :
    step params within odd state = hornerStep params within odd state :=
  Inactive.step_normal capacity _
    (horner_normal params within odd state clean flags canonical selected)

/-- False N saves the entire original Y, including arbitrary capacity high bits. -/
lemma step_inactive_full (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state) (disabled : (Frame.normalBit capacity).get state = false) :
    Frame.work1 (step params within odd state) = Frame.numerator state := by
  unfold step
  rw [horner_inactive params within odd state clean flags disabled]
  exact Inactive.step_saved_numerator capacity state clean disabled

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
    (Frame.work1 (hornerStep params within odd state)).val.testBit index.val = false := by
  have actual := Native.SparseClean.preserves_outside params within ports odd
    (Placement.savedNormal within ports) .retained state (source params state) canonical
    ((Placement.layout within ports).grouping state).2
    (input_grouping params within state clean flags)
    (Frame.work1Bit capacity index) (Placement.high_payload_outside within ports .work1 index above)
  rw [Frame.work1Bit_get, Frame.work1Bit_get, clean] at actual
  exact actual.trans (Nat.zero_testBit index.val)

/-- All capacity bits of true-N A are the correct zero extension, not just an equal low readout. -/
lemma step_active_full (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : (Frame.normalBit capacity).get state = true) :
    Frame.work1 (step params within odd state) = extendedProduct params within state := by
  rw [step_active params within odd state clean flags canonical selected]
  have grouped := horner_grouped_active params within odd state clean flags canonical selected
  have target := congrArg (fun data : Placement.Data within ports => data.1.1.1.2) grouped
  rw [Placement.grouping_target] at target
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  by_cases low : index.val < Arithmetic.Sparse.width params
  · have reading := congrArg (fun value : Arithmetic.Sparse.Word params =>
      value.val.testBit index.val) target
    exact (Frame.Field.lowWord_testBit (Arithmetic.Sparse.width params)
      (Frame.work1 (hornerStep params within odd state)) ⟨index.val, low⟩).symm.trans reading
  · exact (horner_high_zero params within odd state clean flags canonical index (by omega)).trans
      (Nat.testBit_eq_false_of_lt ((Arithmetic.Sparse.Horner.productWord params
        (source params state) (multiplier params state) true).isLt.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- The actual selected product and real high-wire proof establish full-capacity Fits. -/
lemma step_active_canonical (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : (Frame.normalBit capacity).get state = true) :
    (Frame.work1 (step params within odd state)).val < Arithmetic.Sparse.modulus params := by
  rw [step_active_full params within odd state clean flags canonical selected]
  exact Nat.mod_lt _ (Arithmetic.Sparse.modulus_positive params)

private lemma horner_source (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : (Frame.normalBit capacity).get state = true) :
    ports.source.fieldValue (Arithmetic.Sparse.width params) (hornerStep params within odd state) =
      ports.source.fieldValue (Arithmetic.Sparse.width params) state :=
  (Placement.grouping_source within ports _).symm.trans
    (congrArg (fun data : Placement.Data within ports => data.1.1.1.1)
      (horner_grouped_active params within odd state clean flags canonical selected))

private lemma horner_multiplier (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : (Frame.normalBit capacity).get state = true) :
    ports.multiplier.fieldValue (Arithmetic.Sparse.width params)
        (hornerStep params within odd state) =
      ports.multiplier.fieldValue (Arithmetic.Sparse.width params) state :=
  (Placement.grouping_multiplier within ports _).symm.trans
    ((congrArg (fun data : Placement.Data within ports => data.2.1)
      (horner_grouped_active params within odd state clean flags canonical selected)).trans
        (Placement.grouping_multiplier within ports state))

private lemma horner_flags (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : (Frame.normalBit capacity).get state = true) :
    FlagsClean (hornerStep params within odd state) := by
  have grouped := horner_grouped_active params within odd state clean flags canonical selected
  intro index
  have actual := Placement.arithmeticFlagPort_get within ports index
    (hornerStep params within odd state)
  fin_cases index
  · exact actual.symm.trans
      (congrArg (fun data : Placement.Data within ports => data.1.1.2) grouped)
  · exact actual.symm.trans
      (congrArg (fun data : Placement.Data within ports => data.1.2.1) grouped)
  · exact actual.symm.trans
      (congrArg (fun data : Placement.Data within ports => data.1.2.2) grouped)

/-- Every physical non-A system, selected or outside the prefix, survives true-N Horner. -/
lemma horner_other (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (source params state))
    (selected : (Frame.normalBit capacity).get state = true)
    (observed : EncodedBit (Frame.encoding capacity))
    (outsideA : ∀ index, (Frame.work1Bit capacity index).wire ≠ observed.wire) :
    observed.get (hornerStep params within odd state) = observed.get state := by
  classical
  by_cases outside : observed.wire ∉ Set.range (Placement.subsystem within ports).wires
  · exact Native.SparseClean.preserves_outside params within ports odd
      (Placement.savedNormal within ports) .retained state (source params state) canonical
      ((Placement.layout within ports).grouping state).2
      (input_grouping params within state clean flags) observed outside
  · obtain ⟨index, same⟩ := Classical.not_not.mp outside
    change Placement.pickPosition within ports
      (Placement.prefixPicks (Arithmetic.Sparse.width params) index) = observed.wire at same
    generalize Placement.prefixPicks (Arithmetic.Sparse.width params) index = picked at same
    rcases picked with ((sourceIndex | targetIndex) | flag) | multiplierIndex
    · change (ports.source.fieldBit within sourceIndex.rev).wire = observed.wire at same
      rw [← EncodedBit.eq_of_wire_eq _ observed same, WordPort.fieldBit_get,
        horner_source params within odd state clean flags canonical selected,
        ← WordPort.fieldBit_get]
    · change (ports.target.fieldBit within targetIndex.rev).wire = observed.wire at same
      exact False.elim (outsideA (Frame.Field.index within targetIndex.rev) same)
    · change (arithmeticFlag capacity flag).wire = observed.wire at same
      rw [← EncodedBit.eq_of_wire_eq _ observed same]
      exact (horner_flags params within odd state clean flags canonical selected flag).trans
        (flags flag).symm
    · change (ports.multiplier.fieldBit within multiplierIndex.rev).wire = observed.wire at same
      rw [← EncodedBit.eq_of_wire_eq _ observed same, WordPort.fieldBit_get,
        horner_multiplier params within odd state clean flags canonical selected,
        ← WordPort.fieldBit_get]

/-- The complete real save retains all non-A wires, with Canonical required only on true N. -/
lemma step_other (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : FlagsClean state)
    (canonical : (Frame.normalBit capacity).get state = true →
      Arithmetic.Sparse.Canonical params (source params state))
    (observed : EncodedBit (Frame.encoding capacity))
    (outsideA : ∀ index, (Frame.work1Bit capacity index).wire ≠ observed.wire) :
    observed.get (step params within odd state) = observed.get state := by
  by_cases selected : (Frame.normalBit capacity).get state = true
  · rw [step_active params within odd state clean flags (canonical selected) selected]
    exact horner_other params within odd state clean flags (canonical selected) selected observed
      outsideA
  · have disabled : (Frame.normalBit capacity).get state = false := by
      cases value : (Frame.normalBit capacity).get state with
      | false => rfl
      | true => exact False.elim (selected value)
    unfold step
    rw [horner_inactive params within odd state clean flags disabled]
    exact Inactive.step_retained capacity state observed outsideA

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Save.Sparse
