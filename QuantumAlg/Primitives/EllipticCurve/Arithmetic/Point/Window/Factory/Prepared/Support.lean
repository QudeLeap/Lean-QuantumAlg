/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Pushforward.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program

/-!
# Complete loaded Window support from the actual paid G5 result

The original initializer proves the whole basis label after its one physical
preparation and paid coordinate load. The outer G5 sequence retains its actual
history and arbitrary external Reference. The initial N flag follows from that
complete returned-store label; addresses have not yet received Hadamards.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Factory.Prepared

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open scoped BigOperators

local instance {A : Type} : DecidableEq A := Classical.decEq A

private lemma history_diagonal {ctx : RuntimeCtx .quantum} {Reference : Register}
    {H K : Type} [Fintype H] [Fintype K] (state : State ctx Reference H)
    (historyMap : H → K) (target : Store ctx → ctx.register.Index)
    (supported : ∀ original row reference, row ≠ target original.1 →
      (state.block original).matrix (row, reference) (row, reference) = 0) :
    ∀ returned row reference, row ≠ target returned.1 →
      ((state.mapHistory historyMap).block returned).matrix
        (row, reference) (row, reference) = 0 := by
  intro returned row reference outside
  unfold State.mapHistory
  apply ExecutionState.mapClassical_zero_of_fiber
  intro original same
  have stores : original.1 = returned.1 := congrArg Prod.fst same
  exact supported original row reference (by simpa only [stores] using outside)

variable (base : RuntimeCtx .quantum) (w scalarWidth baseCount : Nat)
  (empty : base.quantumWires = [])

/-- The original offset X is read from the same cell beneath the actual single bank. -/
def xRead : CInputRef (context base w scalarWidth baseCount empty) (.unsignedWord w) :=
  Initialization.Prepared.input (classicalCtx base w scalarWidth baseCount) w (layout w)
    (bankKey base w scalarWidth baseCount)
    (classicalCtx base w scalarWidth baseCount).canonicalFreshKey_fresh
    (bank_disjoint base w scalarWidth baseCount empty) (sourceX base w scalarWidth baseCount)

/-- The other actual coordinate is the Y projection of that same retained raw offset. -/
def yRead : CInputRef (context base w scalarWidth baseCount empty) (.unsignedWord w) :=
  Initialization.Prepared.input (classicalCtx base w scalarWidth baseCount) w (layout w)
    (bankKey base w scalarWidth baseCount)
    (classicalCtx base w scalarWidth baseCount).canonicalFreshKey_fresh
    (bank_disjoint base w scalarWidth baseCount empty) (sourceY base w scalarWidth baseCount)

/-- Every word, flag, pool and initial address is fixed by these two actual returned reads. -/
def label (store : Store (context base w scalarWidth baseCount empty)) : Window.Raw w :=
  (Inversion.Normal.Readout.blank w
    (Initialization.Stored.value (xRead base w scalarWidth baseCount empty) store)
    (Initialization.Stored.value (yRead base w scalarWidth baseCount empty) store)
    (false, (false, false)), (0, 0))

/-- The complete raw label is encoded in the same canonical physical Window. -/
def basis (value : Window.Raw w) : (context base w scalarWidth baseCount empty).register.Index :=
  Initialization.Stored.basis (layout w) (sameWires base w scalarWidth baseCount empty) value

private lemma basis_injective : Function.Injective (basis base w scalarWidth baseCount empty) := by
  intro first second same
  apply (Window.encoding w).encode_injective
  apply (layout w).basisEquiv.symm.injective
  exact (basisOfEqualWires (layout w).toQuantum
    (context base w scalarWidth baseCount empty).quantumLayout
    (sameWires base w scalarWidth baseCount empty)).injective same

private lemma initializer_diagonal (services : ClassicalOracleModel)
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (classicalCtx base w scalarWidth baseCount) Reference
      (services.HiddenState × History)) :
    ∀ returned row reference,
      row ≠ basis base w scalarWidth baseCount empty
        (label base w scalarWidth baseCount empty returned.1) →
      (((prepareAndLoad base w scalarWidth baseCount empty services).execute
        environment Reference state).block returned).matrix
          (row, reference) (row, reference) = 0 := by
  exact Initialization.Prepared.code_loaded_diagonal (classicalCtx base w scalarWidth baseCount)
    w (layout w) (bankKey base w scalarWidth baseCount)
    (classicalCtx base w scalarWidth baseCount).canonicalFreshKey_fresh
    (bank_disjoint base w scalarWidth baseCount empty)
    (classicalEmpty base w scalarWidth baseCount empty)
    (sourceX base w scalarWidth baseCount) (sourceY base w scalarWidth baseCount) services
    environment Reference state

/-- Actual G5, one preparation and paid loading establish the full returned-store basis support. -/
lemma code_diagonal (services : ClassicalOracleModel)
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape w scalarWidth))
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History)) :
    ∀ returned row reference,
      row ≠ basis base w scalarWidth baseCount empty
        (label base w scalarWidth baseCount empty returned.1) →
      (((code base w scalarWidth baseCount empty services input).execute
        environment Reference state).block returned).matrix
          (row, reference) (row, reference) = 0 := by
  let first := SmallOrder.Preparation.code (model := StoredWordInput.model services) baseCount input
  let second := prepareAndLoad base w scalarWidth baseCount empty services
  change ∀ returned row reference, _ →
    (((first.seq second).execute environment Reference state).block returned).matrix
      (row, reference) (row, reference) = 0
  rw [Circuit.execute_seq]
  exact history_diagonal _ _
    (fun store => basis base w scalarWidth baseCount empty
      (label base w scalarWidth baseCount empty store))
    (initializer_diagonal base w scalarWidth baseCount empty services environment Reference
      (first.execute environment Reference state))

/-- The complete actual initialized label has N false before the original intrinsic seed. -/
lemma label_normal (store : Store (context base w scalarWidth baseCount empty)) :
    (Window.pointBit w (Frame.normalBit w)).get
      (label base w scalarWidth baseCount empty store) = false := rfl

/-- Every nonzero diagonal identifies the whole actual loaded raw label, including all high bits. -/
lemma code_supported_label (services : ClassicalOracleModel)
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape w scalarWidth))
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (returned) (value : Window.Raw w) (reference : Reference.Index)
    (nonzero : (((code base w scalarWidth baseCount empty services input).execute
      environment Reference state).block returned).matrix
        (basis base w scalarWidth baseCount empty value, reference)
        (basis base w scalarWidth baseCount empty value, reference) ≠ 0) :
    value = label base w scalarWidth baseCount empty returned.1 := by
  by_contra different
  have outside : basis base w scalarWidth baseCount empty value ≠
      basis base w scalarWidth baseCount empty
        (label base w scalarWidth baseCount empty returned.1) :=
    fun same => different (basis_injective base w scalarWidth baseCount empty same)
  exact nonzero (code_diagonal base w scalarWidth baseCount empty services input
    environment Reference state returned _ reference outside)

/-- N false is a consequence of the same full CQ program, with no prepared-state input promise. -/
lemma code_normal_zero (services : ClassicalOracleModel)
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape w scalarWidth))
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (returned) (value : Window.Raw w) (reference : Reference.Index)
    (nonzero : (((code base w scalarWidth baseCount empty services input).execute
      environment Reference state).block returned).matrix
        (basis base w scalarWidth baseCount empty value, reference)
        (basis base w scalarWidth baseCount empty value, reference) ≠ 0) :
    (Window.pointBit w (Frame.normalBit w)).get value = false := by
  rw [code_supported_label base w scalarWidth baseCount empty services input
    environment Reference state returned value reference nonzero]
  exact label_normal base w scalarWidth baseCount empty returned.1

end
end Factory.Prepared
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
