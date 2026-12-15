/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Doubling.Semantics
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Doubling.Allocation
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Initialization.Restricted

/-!
# Actual caller result of stored-p/a classical doubling

Real six-word allocation supplies every required separation, including the
original a-word through all three earlier writes. The caller's initial
p-word guard then suffices for one exact raw finite point destination write
after the prefix and affine workspaces are released. The a-word is read from
the same original caller Store. No caller a-separation, canonical input,
prime modulus or curve-certificate premise is introduced. Full CQ execution
retains arbitrary references, hidden service state and complete histories.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {width : Nat}

/-- Raw finite doubling depends on the actual original a-word rather than a curve certificate. -/
def doublingOutputValue (spec : ModulusSpec width) (a : CShape.Word width)
    (point : CShape.Value (PointEquality.RawPointShape width)) :
    CShape.Value (PointShape width) :=
  let x := point.second.first
  let y := point.second.second
  let values := doublingValues spec a x y
  Add.Native.affineOutputValue spec x x y values.numerator values.denominator

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind}

/-- Actual allocation and release return one caller write from the original stored p and a. -/
lemma doublingInto_completeRecord (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (point : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width)) :
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
        (doublingInto (model := model) modulus curveA point output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (doublingInto (model := model) modulus curveA point output).execute environment Reference
          state = state.mapClassical (fun entry =>
            let result := record (entry.1, entry.2.1)
            (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        (before.1.read (classifierRead modulus)).toNat = spec.modulus →
        (record before).1.1 = before.1.write output
          (doublingOutputValue spec (before.1.read curveA) (before.1.read point)) := by
  apply withCells_actualRecord_initialized_restricted_post (environment := environment) ctx
    (doublingShapes width)
    (fun cells _ transport _ => doublingBody (model := model) (transport.liftWrite modulus)
      (transport.liftInput curveA) (transport.liftInput (.first (.second point)))
      (transport.liftInput (.second (.second point))) (doublingScratch cells)
      (transport.liftWrite output))
    (fun source target => (source.read (classifierRead modulus)).toNat = spec.modulus →
      target = source.write output
        (doublingOutputValue spec (source.read curveA) (source.read point)))
  intro inner cells distinct transport separated
  refine ⟨doublingBodyStep (model := model) (environment := environment) spec
    (transport.liftWrite modulus) (transport.liftInput curveA)
    (transport.liftInput (.first (.second point)))
    (transport.liftInput (.second (.second point))) (doublingScratch cells)
    (transport.liftWrite output),
    doublingBody_execute (model := model) (environment := environment) spec
      (transport.liftWrite modulus) (transport.liftInput curveA)
      (transport.liftInput (.first (.second point)))
      (transport.liftInput (.second (.second point))) (doublingScratch cells)
      (transport.liftWrite output), ?_⟩
  intro before _initialized represents
  let source := transport.restrict before.1
  have reads : transport.ReadsAs source before.1 :=
    transport.workspaceTransport_restrict_readsAs before.1
  have actualModulus :
      (before.1.read (classifierRead (transport.liftWrite modulus))).toNat = spec.modulus := by
    change (before.1.read (transport.liftInput (classifierRead modulus))).toNat = spec.modulus
    rw [reads (classifierRead modulus)]
    exact represents
  let values := doublingValues spec (source.read curveA) (source.read point).second.first
    (source.read point).second.second
  have returned : transport.ReadsAs
      (source.write output (doublingOutputValue spec (source.read curveA) (source.read point)))
      (doublingBodyStep (model := model) (environment := environment) spec
        (transport.liftWrite modulus) (transport.liftInput curveA)
        (transport.liftInput (.first (.second point)))
        (transport.liftInput (.second (.second point))) (doublingScratch cells)
        (transport.liftWrite output) before).1.1 := by
    rw [allocatedDoublingBodyStep_values (model := model) (environment := environment) spec
      modulus curveA (.first (.second point)) (.second (.second point)) output cells distinct
      transport separated before.1 before.2 actualModulus,
      reads curveA, reads (.first (.second point)), reads (.second (.second point))]
    exact Transport.workspaceTransport_readsAs_write transport
      (Add.Native.doublingArithmeticStore_readsAs cells transport separated source before.1 reads
        values) output (doublingOutputValue spec (source.read curveA) (source.read point))
  exact (transport.workspaceTransport_readsAs_restrict_iff).mp returned

/-- A specification selects the actual record; the fixed program itself has only stored refs. -/
def doublingIntoStep (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (point : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width)) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (doublingInto (model := model) modulus curveA point output).Path :=
  Classical.choose (doublingInto_completeRecord (environment := environment) spec modulus
    curveA point output)

/-- The same actual caller path retains all reference blocks, hidden state and prior history. -/
lemma doublingInto_execute (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (point : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width)) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (doublingInto (model := model) modulus curveA point output).execute environment Reference
      state = state.mapClassical (fun entry =>
        let result := doublingIntoStep (environment := environment) spec modulus curveA point
          output (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) :=
  (Classical.choose_spec (doublingInto_completeRecord (environment := environment) spec modulus
    curveA point output)).1 Reference state

/-- The initial caller p guard gives the sole result write using its original actual a-word. -/
lemma doublingIntoStep_store (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (point : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width)) (store : Store ctx)
    (hidden : model.HiddenState)
    (represents : (store.read (classifierRead modulus)).toNat = spec.modulus) :
    (doublingIntoStep (environment := environment) spec modulus curveA point output
      (store, hidden)).1.1 =
        store.write output (doublingOutputValue spec (store.read curveA) (store.read point)) :=
  (Classical.choose_spec (doublingInto_completeRecord (environment := environment) spec modulus
    curveA point output)).2 (store, hidden) represents

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
