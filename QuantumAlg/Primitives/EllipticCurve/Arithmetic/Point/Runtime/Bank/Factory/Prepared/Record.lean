/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Program
import all QuantumAlg.Core.Execution.Owned.ClassicalInputs.Map
import all QuantumAlg.Core.Execution.State.Support

/-!
# Actual source records through the two physical preparations

Every live initialized output comes from the same actual returned classical
block. The two owned entries preserve all original structural reads and the
complete service and history labels, including the actual sampled-offset and
table cells. No replacement classical record is introduced.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
  (empty : base.quantumWires = [])

/-- The table transport and preparation's existing input lift use identical structural leaves. -/
lemma transport_input {shape : CShape}
    (input : CInputRef (classicalCtx base w capacity baseCount) shape) :
    (transport base w capacity baseCount empty).liftInput input =
      Initialization.callerInput (classicalCtx base w capacity baseCount) w
        (classicalEmpty base w capacity baseCount empty) (windowKey base w capacity baseCount)
        (classicalCtx base w capacity baseCount).canonicalFreshKey_fresh
        (prefixKey base w capacity baseCount empty)
        (windowCtx base w capacity baseCount empty).canonicalFreshKey_fresh input := by
  let first : ∀ {shape : CShape}, CStorageRef (classicalCtx base w capacity baseCount) shape →
      CStorageRef (windowCtx base w capacity baseCount empty) shape := fun ref =>
    ref.underOwnedLayout (windowKey base w capacity baseCount)
      (Initialization.windowLayout w).toQuantum
      (classicalCtx base w capacity baseCount).canonicalFreshKey_fresh
      (Initialization.window_disjoint _ w (classicalEmpty base w capacity baseCount empty))
  let second : ∀ {shape : CShape}, CStorageRef (windowCtx base w capacity baseCount empty) shape →
      CStorageRef (context base w capacity baseCount empty) shape := fun ref =>
    ref.underOwnedLayout (prefixKey base w capacity baseCount empty)
      (RuntimeBank.Prepared.layout w)
      (windowCtx base w capacity baseCount empty).canonicalFreshKey_fresh
      (Initialization.prefix_disjoint _ w (classicalEmpty base w capacity baseCount empty)
        (windowKey base w capacity baseCount)
        (classicalCtx base w capacity baseCount).canonicalFreshKey_fresh)
  change CInputRef.mapStorage (fun ref => second (first ref)) input = _
  rw [CInputRef.input_mapStorage_compose first second]
  dsimp only [first, second, Initialization.callerInput]
  rw [CInputRef.input_mapStorage_underOwnedLayout,
    CInputRef.input_mapStorage_underOwnedLayout]

/-- Every real initialized output retains the same supported prior block and all its reads. -/
lemma prepareBank_supported_read (services : ClassicalOracleModel)
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (classicalCtx base w capacity baseCount) Reference
      (services.HiddenState × History))
    (returned)
    (positive : 0 < (((prepareBank base w capacity baseCount empty services).execute
      environment Reference state).block returned).mass) :
    ∃ original, 0 < (state.block original).mass ∧
      ∀ {shape : CShape} (input : CInputRef (classicalCtx base w capacity baseCount) shape),
        returned.1.read ((transport base w capacity baseCount empty).liftInput input) =
          original.1.read input := by
  obtain ⟨original, supported, reads⟩ := Initialization.code_supported_read
    (classicalCtx base w capacity baseCount) w (classicalEmpty base w capacity baseCount empty)
    (windowKey base w capacity baseCount)
    (classicalCtx base w capacity baseCount).canonicalFreshKey_fresh
    (prefixKey base w capacity baseCount empty)
    (windowCtx base w capacity baseCount empty).canonicalFreshKey_fresh
    services environment Reference state returned positive
  refine ⟨original, supported, ?_⟩
  intro shape input
  rw [transport_input]
  exact reads input

/-- Full actual preparation output reads come from one supported block of that same paid prefix. -/
lemma code_supported_read (services : ClassicalOracleModel)
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape w capacity))
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (returned)
    (positive : 0 < (((code base w capacity baseCount empty services input).execute
      environment Reference state).block returned).mass) :
    ∃ original, 0 < (((SmallOrder.Preparation.code (model := StoredWordInput.model services)
      baseCount input).execute environment Reference state).block original).mass ∧
      ∀ {shape : CShape} (observed : CInputRef (classicalCtx base w capacity baseCount) shape),
        returned.1.read ((transport base w capacity baseCount empty).liftInput observed) =
          original.1.read observed := by
  let first := SmallOrder.Preparation.code (model := StoredWordInput.model services)
    baseCount input
  let second := prepareBank base w capacity baseCount empty services
  change 0 < (((first.seq second).execute environment Reference state).block returned).mass
    at positive
  rw [Circuit.execute_seq] at positive
  let property : Store (context base w capacity baseCount empty) → Prop := fun output =>
    ∃ original, 0 < ((first.execute environment Reference state).block original).mass ∧
      ∀ {shape : CShape} (observed : CInputRef (classicalCtx base w capacity baseCount) shape),
        output.read ((transport base w capacity baseCount empty).liftInput observed) =
          original.1.read observed
  change property returned.1
  exact State.supported_store_mapHistory
    (second.execute environment Reference (first.execute environment Reference state))
    (fun history => (history.1, (history.2.1.1, (history.2.1.2, history.2.2)))) property
    (fun nested supported => prepareBank_supported_read base w capacity baseCount empty
      services environment Reference (first.execute environment Reference state)
      nested supported) returned positive

end
end Factory.Prepared
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
