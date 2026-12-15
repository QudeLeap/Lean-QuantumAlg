/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Result
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Correctness

/-!
# Actual bounded search through allocation and release

The same record describes the full execution and the returned caller store.
The allocated cursor is released after the actual output instruction. A valid
small-order instance returns a represented scalar without changing any other
caller cell, reference block, or earlier execution history.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan

open Execution ClassicalWorkspace

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {environment : model.Environment} {ctx : RuntimeCtx model.kind}
  {width capacity outputWidth : Nat}

/-- The actual allocated scan returns its scalar and preserves the complete caller state. -/
lemma into_solutionRecord (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width))
    (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (outputFits : capacity ≤ outputWidth) :
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
        (into (model := model) capacity modulus curveA generator target output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (into (model := model) capacity modulus curveA generator target output).execute
            environment Reference state = state.mapClassical (fun entry =>
          let result := record (entry.1, entry.2.1)
          (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        (before.1.read (read modulus)).toNat = curve.field.modulus →
        before.1.read curveA = Add.Native.doublingCurveAWord curve →
        ∀ generatorPoint goal : ClassicalAlgorithms.EllipticCurve.Point curve,
          PointRepresents curve (before.1.read generator) generatorPoint →
          PointRepresents curve (before.1.read target) goal →
          (before.1.read order).toNat ≤ scanBound capacity →
          (∃ index < (before.1.read order).toNat, index • generatorPoint = goal) →
          ∃ scalar < (before.1.read order).toNat,
            (CShape.wordOfNat outputWidth scalar).toNat = scalar ∧
            scalar • generatorPoint = goal ∧
            (record before).1.1 =
              before.1.write output (.optionSome (CShape.wordOfNat outputWidth scalar)) := by
  apply withCells_actualRecord_post environment ctx (scratchShapes width capacity)
    (fun cells _ transport _ => body (transport.liftWrite modulus)
      (transport.liftInput curveA) (transport.liftInput generator) (transport.liftInput target)
      (scratchOfCells cells) (transport.liftWrite output))
    (fun source returned =>
      (source.read (read modulus)).toNat = curve.field.modulus →
      source.read curveA = Add.Native.doublingCurveAWord curve →
      ∀ generatorPoint goal : ClassicalAlgorithms.EllipticCurve.Point curve,
        PointRepresents curve (source.read generator) generatorPoint →
        PointRepresents curve (source.read target) goal →
        (source.read order).toNat ≤ scanBound capacity →
        (∃ index < (source.read order).toNat, index • generatorPoint = goal) →
        ∃ scalar < (source.read order).toNat,
          (CShape.wordOfNat outputWidth scalar).toNat = scalar ∧
          scalar • generatorPoint = goal ∧
          returned = source.write output (.optionSome (CShape.wordOfNat outputWidth scalar)))
  intro inner cells distinct transport separated
  refine ⟨bodyRecord (environment := environment) curve.field (transport.liftWrite modulus)
      (transport.liftInput curveA) (transport.liftInput generator) (transport.liftInput target)
      (scratchOfCells cells) (transport.liftWrite output),
    body_execute curve.field (transport.liftWrite modulus) (transport.liftInput curveA)
      (transport.liftInput generator) (transport.liftInput target) (scratchOfCells cells)
      (transport.liftWrite output), ?_⟩
  intro source before reads
  let after := (bodyRecord (environment := environment) curve.field
    (transport.liftWrite modulus) (transport.liftInput curveA) (transport.liftInput generator)
    (transport.liftInput target) (scratchOfCells cells) (transport.liftWrite output) before).1.1
  refine ⟨transport.restrict after, ?_, transport.workspaceTransport_restrict_readsAs after⟩
  intro actualModulus actualA generatorPoint goal actualGenerator actualTarget small covered
  obtain ⟨scalar, belowOrder, fits, solves, returned⟩ :=
    bodyRecord_solution curve modulus curveA generator target order output cells transport
      separated source before reads actualModulus actualA generatorPoint goal actualGenerator
      actualTarget small covered outputFits
  exact ⟨scalar, belowOrder, fits, solves,
    transport.workspaceTransport_readsAs_restrict_iff.mp returned⟩

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan
