/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Generic.Execution
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Generic.Semantics
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Initialization.Restricted

/-!
# Actual caller result of stored-modulus generic addition

The real two-cell prefix allocation supplies every required separation.
The caller's original p-word guard suffices for the exact raw finite result
after all prefix and affine workspaces are released. Quantum references,
hidden service state, collision fibres and complete histories are retained.
This result is a raw Store equation, separate from a field or group law.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Actual prefix allocation and release return precisely one nominal caller point write. -/
lemma genericInto_completeRecord (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (left right : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width)) :
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
        (genericInto (model := model) modulus left right output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (genericInto (model := model) modulus left right output).execute environment Reference
          state = state.mapClassical (fun entry =>
            let result := record (entry.1, entry.2.1)
            (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        (before.1.read (classifierRead modulus)).toNat = spec.modulus →
        (record before).1.1 = before.1.write output
          (Add.Native.genericOutputValue spec (before.1.read left) (before.1.read right)) := by
  apply withCells_actualRecord_initialized_restricted_post (environment := environment) ctx
    (genericShapes width)
    (fun cells _ transport _ => genericBody (model := model) (transport.liftWrite modulus)
      (transport.liftInput (.first (.second left)))
      (transport.liftInput (.second (.second left)))
      (transport.liftInput (.first (.second right)))
      (transport.liftInput (.second (.second right))) cells.tail.head.ref cells.head.ref
      (transport.liftWrite output))
    (fun source target => (source.read (classifierRead modulus)).toNat = spec.modulus →
      target = source.write output
        (Add.Native.genericOutputValue spec (source.read left) (source.read right)))
  intro inner cells distinct transport separated
  refine ⟨genericBodyStep (environment := environment) spec (transport.liftWrite modulus)
    (transport.liftInput (.first (.second left)))
    (transport.liftInput (.second (.second left)))
    (transport.liftInput (.first (.second right)))
    (transport.liftInput (.second (.second right))) cells.tail.head.ref cells.head.ref
    (transport.liftWrite output), genericBody_execute _ _ _ _ _ _ _ _ _, ?_⟩
  intro before _initialized represents
  let source := transport.restrict before.1
  have reads : transport.ReadsAs source before.1 :=
    transport.workspaceTransport_restrict_readsAs before.1
  have actualModulus :
      (before.1.read (classifierRead (transport.liftWrite modulus))).toNat = spec.modulus := by
    change (before.1.read (transport.liftInput (classifierRead modulus))).toNat = spec.modulus
    rw [reads (classifierRead modulus)]
    exact represents
  let numerator := Field.Native.subtractionWord spec (source.read right).second.second
    (source.read left).second.second
  let denominator := Field.Native.subtractionWord spec (source.read right).second.first
    (source.read left).second.first
  have prefixReads : transport.ReadsAs source
      ((before.1.write cells.tail.head.ref numerator).write cells.head.ref denominator) := by
    intro shape input
    rw [Store.read_write_of_not_mem_storageKeys _ cells.head.ref _
      (transport.liftInput input)
      (Add.Native.genericCells_denominator_avoids cells transport separated input),
      Store.read_write_of_not_mem_storageKeys _ cells.tail.head.ref _ (transport.liftInput input)
        (Add.Native.genericCells_numerator_avoids cells transport separated input)]
    exact reads input
  have returned : transport.ReadsAs
      (source.write output
        (Add.Native.genericOutputValue spec (source.read left) (source.read right)))
      (genericBodyStep (environment := environment) spec (transport.liftWrite modulus)
        (transport.liftInput (.first (.second left)))
        (transport.liftInput (.second (.second left)))
        (transport.liftInput (.first (.second right)))
        (transport.liftInput (.second (.second right))) cells.tail.head.ref cells.head.ref
        (transport.liftWrite output) before).1.1 := by
    rw [genericBodyStep_store spec (transport.liftWrite modulus) _ _ _ _ _ _ _
      (Add.Native.genericCells_separation (.first (.second left)) (.second (.second left))
        (.first (.second right)) (.second (.second right)) cells distinct transport separated)
      before.1 before.2 actualModulus,
      reads (.first (.second left)), reads (.second (.second left)),
      reads (.first (.second right)), reads (.second (.second right))]
    exact Transport.workspaceTransport_readsAs_write transport prefixReads output
      (Add.Native.genericOutputValue spec (source.read left) (source.read right))
  exact (transport.workspaceTransport_readsAs_restrict_iff).mp returned

/-- The mathematical modulus is a record parameter; the program itself reads its p-word. -/
def genericIntoStep (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (left right : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width)) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (genericInto (model := model) modulus left right output).Path :=
  Classical.choose (genericInto_completeRecord (environment := environment) spec modulus left
    right output)

/-- The same certified caller record retains the complete arbitrary-reference CQ execution. -/
lemma genericInto_execute (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (left right : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width)) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (genericInto (model := model) modulus left right output).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := genericIntoStep (environment := environment) spec modulus left right output
          (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) :=
  (Classical.choose_spec (genericInto_completeRecord (environment := environment) spec modulus
    left right output)).1 Reference state

/-- The original caller guard yields the sole actual output write for every finite input. -/
lemma genericIntoStep_store (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (left right : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width)) (store : Store ctx)
    (hidden : model.HiddenState)
    (represents : (store.read (classifierRead modulus)).toNat = spec.modulus) :
    (genericIntoStep (environment := environment) spec modulus left right output
      (store, hidden)).1.1 = store.write output
        (Add.Native.genericOutputValue spec (store.read left) (store.read right)) :=
  (Classical.choose_spec (genericInto_completeRecord (environment := environment) spec modulus
    left right output)).2 (store, hidden) represents

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
