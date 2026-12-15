/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Affine.Semantics
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Affine.Chronology
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Initialization.Restricted

/-!
# Actual caller result of the stored-modulus affine tail

Real lexical allocation supplies the scratch separation and the false tag.
The input modulus guard is transported from the actual caller Store, then
preserved through the nine chronological updates. Restriction and release
return precisely one caller point write. The interpreter equation retains
arbitrary quantum references, persistent service state and complete history.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Actual allocation and release return one caller point write under the original p-word guard. -/
lemma affineInto_completeRecord (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width)) :
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
        (affineInto (model := model) modulus leftX rightX leftY numerator denominator output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (affineInto (model := model) modulus leftX rightX leftY numerator denominator
          output).execute environment Reference state = state.mapClassical (fun entry =>
            let result := record (entry.1, entry.2.1)
            (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        (before.1.read (classifierRead modulus)).toNat = spec.modulus →
        (record before).1.1 = before.1.write output
          (Add.Native.affineOutputValue spec (before.1.read leftX) (before.1.read rightX)
            (before.1.read leftY) (before.1.read numerator) (before.1.read denominator)) := by
  apply withCells_actualRecord_initialized_restricted_post (environment := environment) ctx
    (affineShapes width)
    (fun cells _ transport _ => affineBody (model := model) (transport.liftWrite modulus)
      (transport.liftInput leftX) (transport.liftInput rightX) (transport.liftInput leftY)
      (transport.liftInput numerator) (transport.liftInput denominator) (affineScratch cells)
      (transport.liftWrite output))
    (fun source target => (source.read (classifierRead modulus)).toNat = spec.modulus →
      target = source.write output (Add.Native.affineOutputValue spec (source.read leftX)
        (source.read rightX) (source.read leftY) (source.read numerator) (source.read denominator)))
  intro inner cells distinct transport separated
  refine ⟨affineBodyStep (environment := environment) spec (transport.liftWrite modulus)
    (transport.liftInput leftX) (transport.liftInput rightX) (transport.liftInput leftY)
    (transport.liftInput numerator) (transport.liftInput denominator) (affineScratch cells)
    (transport.liftWrite output), affineBody_execute _ _ _ _ _ _ _ _ _, ?_⟩
  intro before initialized represents
  let source := transport.restrict before.1
  have reads : transport.ReadsAs source before.1 :=
    transport.workspaceTransport_restrict_readsAs before.1
  have actualModulus :
      (before.1.read (classifierRead (transport.liftWrite modulus))).toNat = spec.modulus := by
    change (before.1.read (transport.liftInput (classifierRead modulus))).toNat = spec.modulus
    rw [reads (classifierRead modulus)]
    exact represents
  let values := Add.Native.affineValues spec (source.read leftX) (source.read rightX)
    (source.read leftY) (source.read numerator) (source.read denominator)
  have returned : transport.ReadsAs (source.write output (values.point (.bit false)))
      (affineBodyStep (environment := environment) spec (transport.liftWrite modulus)
        (transport.liftInput leftX) (transport.liftInput rightX) (transport.liftInput leftY)
        (transport.liftInput numerator) (transport.liftInput denominator) (affineScratch cells)
        (transport.liftWrite output) before).1.1 := by
    rw [affineBodyStep_values spec (transport.liftWrite modulus) (transport.liftInput leftX)
      (transport.liftInput rightX) (transport.liftInput leftY) (transport.liftInput numerator)
      (transport.liftInput denominator) (affineScratch cells) (transport.liftWrite output)
      (Add.Native.affineScratch_separation leftX rightX leftY numerator denominator cells distinct
        transport separated) before.1 before.2 actualModulus,
      reads leftX, reads rightX, reads leftY, reads numerator, reads denominator,
      Add.Native.affineScratch_tag_initialized cells before.1 initialized]
    exact Transport.workspaceTransport_readsAs_write transport
      (Add.Native.affineArithmeticStore_readsAs cells transport separated source before.1 reads
        values) output (values.point (.bit false))
  exact (transport.workspaceTransport_readsAs_restrict_iff).mp returned

/-- A semantic specification chooses the actual record; the fixed program reads its real p-word. -/
def affineIntoStep (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width)) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (affineInto (model := model) modulus leftX rightX leftY numerator denominator output).Path :=
  Classical.choose (affineInto_completeRecord (environment := environment) spec modulus leftX
    rightX leftY numerator denominator output)

/-- Full arbitrary-reference execution uses the same actual path and history record. -/
lemma affineInto_execute (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width)) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (affineInto (model := model) modulus leftX rightX leftY numerator denominator output).execute
      environment Reference state = state.mapClassical (fun entry =>
        let result := affineIntoStep (environment := environment) spec modulus leftX rightX leftY
          numerator denominator output (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) :=
  (Classical.choose_spec (affineInto_completeRecord (environment := environment) spec modulus
    leftX rightX leftY numerator denominator output)).1 Reference state

/-- The real caller p-word suffices for the exact sole destination update on raw finite operands. -/
lemma affineIntoStep_store (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width)) (store : Store ctx) (hidden : model.HiddenState)
    (represents : (store.read (classifierRead modulus)).toNat = spec.modulus) :
    (affineIntoStep (environment := environment) spec modulus leftX rightX leftY numerator
      denominator output (store, hidden)).1.1 = store.write output
        (Add.Native.affineOutputValue spec (store.read leftX) (store.read rightX)
          (store.read leftY) (store.read numerator) (store.read denominator)) :=
  (Classical.choose_spec (affineInto_completeRecord (environment := environment) spec modulus
    leftX rightX leftY numerator denominator output)).2 (store, hidden) represents

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
