/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Load.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Fields.Support

/-!
# Full physical labels after loading the actual sampled offset

The paid coordinate loader consumes the same returned offset references. The
complete live label fixes its entire auxiliary workspace, every high bit,
all flags and suffix coordinates. Arbitrary incoming classical data, service
state, chronological history and external Reference remain in the real CQ
execution. No numerical-domain or prepared-input premise constructs this code.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Load

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve

local instance {A : Type} : DecidableEq A := Classical.decEq A

private lemma history_diagonal_support {ctx : RuntimeCtx .quantum} {Reference : Register}
    {H K : Type} [Fintype H] [Fintype K]
    (state : State ctx Reference H) (historyMap : H → K)
    (allowed : Store ctx → ctx.register.Index → Prop)
    (supported : ∀ entry row reference, ¬allowed entry.1 row →
      (state.block entry).matrix (row, reference) (row, reference) = 0) :
    ∀ returned row reference, ¬allowed returned.1 row →
      ((state.mapHistory historyMap).block returned).matrix
        (row, reference) (row, reference) = 0 := by
  intro returned row reference outside
  unfold State.mapHistory
  rw [ExecutionState.mapClassical_block_matrix, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro entry _
  split_ifs with same
  · have stores : entry.1 = returned.1 := congrArg Prod.fst same
    exact supported entry row reference (by simpa only [stores] using outside)
  · rfl

variable (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
  (empty : base.quantumWires = [])

/-- The initial load and each fresh restart read two actual words into the same blank prefix. -/
def coordinateLabel {ctx : RuntimeCtx .quantum} {width : Nat}
    (x y : CInputRef ctx (.unsignedWord width)) (store : Store ctx) : Prefix width :=
  (RuntimeWorkspace.zero width,
    (Inversion.Normal.Readout.blank (width + 1)
      (Window.Initialization.Fields.extend (Nat.le_succ width)
        (Gate.ClassicalMask.WordPair.value x store))
      (Window.Initialization.Fields.extend (Nat.le_succ width)
        (Gate.ClassicalMask.WordPair.value y store))
      (false, (false, false)), (0, 0)))

/-- Full physical label supplied by this same Store's two actual coordinate reads. -/
def label (store : Store (context base w capacity baseCount empty)) : Prefix w :=
  coordinateLabel (xRead base w capacity baseCount empty) (yRead base w capacity baseCount empty)
    store

/-- The actual paid preparation and coordinate loader are one fixed chronological program. -/
def withCoordinates (services : ClassicalOracleModel)
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape w capacity)) :
    Circuit (StoredWordInput.model services) base (context base w capacity baseCount empty) :=
  (Prepared.code base w capacity baseCount empty services input).seq
    (code base w capacity baseCount empty services)

private def allowed (store : Store (context base w capacity baseCount empty))
    (row : (context base w capacity baseCount empty).register.Index) : Prop :=
  Window.Initialization.Fields.LoadedBasisWith (Nat.le_succ w)
    (RuntimeWorkspace.encoding w) (QubitLayout.canonical (prefixEncoding w).width)
    (complete_wires base w capacity baseCount empty) (false, (false, false)) (0, 0)
    (fun saved => saved = RuntimeWorkspace.zero w)
    (xRead base w capacity baseCount empty) (yRead base w capacity baseCount empty) store row

private lemma prepared_blank_diagonal (services : ClassicalOracleModel)
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape w capacity))
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History)) :
    ∀ entry row reference,
      ¬Window.Initialization.Fields.BlankBasisWith (RuntimeWorkspace.encoding w)
        (QubitLayout.canonical (prefixEncoding w).width)
        (complete_wires base w capacity baseCount empty) (false, (false, false)) (0, 0)
        (fun saved => saved = RuntimeWorkspace.zero w) row →
      (((Prepared.code base w capacity baseCount empty services input).execute
        environment Reference state).block entry).matrix
        (row, reference) (row, reference) = 0 := by
  intro entry row reference outside
  apply BasisSeeded.block_diagonal_zero _ _
    (Prepared.code_zero_supported base w capacity baseCount empty services input environment
      Reference state) entry row ?_ reference
  intro same
  apply outside
  exact ⟨RuntimeWorkspace.zero w, rfl, same⟩

private lemma loaded_preparation_diagonal (services : ClassicalOracleModel)
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape w capacity))
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History)) :
    ∀ entry row reference,
      ¬allowed base w capacity baseCount empty entry.1 row →
      (((code base w capacity baseCount empty services).execute environment Reference
        ((Prepared.code base w capacity baseCount empty services input).execute
          environment Reference state)).block entry).matrix
            (row, reference) (row, reference) = 0 := by
  exact Window.Initialization.Fields.code_loaded_diagonal_with_prefix (Nat.le_succ w)
    (RuntimeWorkspace.encoding w) (QubitLayout.canonical (prefixEncoding w).width)
    (complete_wires base w capacity baseCount empty) (false, (false, false)) (0, 0)
    (fun saved => saved = RuntimeWorkspace.zero w)
    (windowBank base w capacity baseCount empty) (positions base w capacity baseCount empty)
    (placement base w capacity baseCount empty)
    (xRead base w capacity baseCount empty) (yRead base w capacity baseCount empty)
    services environment Reference
    ((Prepared.code base w capacity baseCount empty services input).execute
      environment Reference state)
    (prepared_blank_diagonal base w capacity baseCount empty services input
      environment Reference state)

/-- Actual loading retains precisely the complete canonical label of its returned Store. -/
lemma withCoordinates_diagonal (services : ClassicalOracleModel)
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape w capacity))
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History)) :
    ∀ returned row reference, ¬allowed base w capacity baseCount empty returned.1 row →
      (((withCoordinates base w capacity baseCount empty services input).execute
        environment Reference state).block returned).matrix
          (row, reference) (row, reference) = 0 := by
  let prepared := Prepared.code base w capacity baseCount empty services input
  let load := code base w capacity baseCount empty services
  change ∀ returned row reference, _ →
    (((prepared.seq load).execute environment Reference state).block returned).matrix
      (row, reference) (row, reference) = 0
  rw [Circuit.execute_seq]
  exact history_diagonal_support _ _ (allowed base w capacity baseCount empty)
    (loaded_preparation_diagonal base w capacity baseCount empty services input
      environment Reference state)

/-- The same actual loaded physical label always has N zero before resident seeding. -/
lemma label_normal (store : Store (context base w capacity baseCount empty)) :
    (Window.Control.normalBit (w + 1)).get (label base w capacity baseCount empty store).2 =
      false := rfl

/-- A nonzero diagonal determines the complete loaded label from this actual returned Store. -/
lemma withCoordinates_supported_label (services : ClassicalOracleModel)
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape w capacity))
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (returned) (value : Prefix w) (reference : Reference.Index)
    (nonzero : (((withCoordinates base w capacity baseCount empty services input).execute
      environment Reference state).block returned).matrix
        (Prepared.basis base w capacity baseCount empty value, reference)
        (Prepared.basis base w capacity baseCount empty value, reference) ≠ 0) :
    value = label base w capacity baseCount empty returned.1 := by
  have permitted : allowed base w capacity baseCount empty returned.1
      (Prepared.basis base w capacity baseCount empty value) := by
    by_contra outside
    exact nonzero (withCoordinates_diagonal base w capacity baseCount empty services input
      environment Reference state returned _ reference outside)
  have actual := (Window.Initialization.Fields.loadedBasisWith_eq (Nat.le_succ w)
    (RuntimeWorkspace.encoding w) (QubitLayout.canonical (prefixEncoding w).width)
    (complete_wires base w capacity baseCount empty) (false, (false, false)) (0, 0)
    (RuntimeWorkspace.zero w) (xRead base w capacity baseCount empty)
    (yRead base w capacity baseCount empty) returned.1
    (Prepared.basis base w capacity baseCount empty value)).mp permitted
  exact Prepared.basis_injective base w capacity baseCount empty actual

/-- N zero is derived from this real full CQ execution after both paid coordinate loads. -/
lemma withCoordinates_normal_zero (services : ClassicalOracleModel)
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape w capacity))
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (returned) (value : Prefix w) (reference : Reference.Index)
    (nonzero : (((withCoordinates base w capacity baseCount empty services input).execute
      environment Reference state).block returned).matrix
        (Prepared.basis base w capacity baseCount empty value, reference)
        (Prepared.basis base w capacity baseCount empty value, reference) ≠ 0) :
    (Window.Control.normalBit (w + 1)).get value.2 = false := by
  rw [withCoordinates_supported_label base w capacity baseCount empty services input
    environment Reference state returned value reference nonzero]
  exact label_normal base w capacity baseCount empty returned.1

end
end Factory.Prepared.Load
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
