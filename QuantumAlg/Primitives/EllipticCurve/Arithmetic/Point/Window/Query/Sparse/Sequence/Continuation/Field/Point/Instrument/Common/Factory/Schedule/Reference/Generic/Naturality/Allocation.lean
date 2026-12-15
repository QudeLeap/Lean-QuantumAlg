/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Naturality
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction

/-! # Reference naturality through the actual classical allocation callbacks

The original recursive allocator supplies its real typed cells, separation,
transport, physical-wire equality and workspace prefix. Each actual lexical
scope retains the complete input/output History while consuming its child's
full reference naturality law [dW19, qcnotes.tex:5381,5405,5409].
-/

namespace QuantumAlg.Execution.ClassicalWorkspace

noncomputable section

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {outer ctx : RuntimeCtx .quantum}

/-- The real transport-based allocator composes the exact naturality of its actual callback. -/
private lemma withCellsWithQuantumWiresFrom_reference_natural
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport outer inner) → cells.TransportSeparated lift →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit (.quantum gates oracles operations services) inner inner)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (bodyNatural : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (lift : Transport outer inner)
      (separated : cells.TransportSeparated lift)
      (innerSame : outer.quantumWires = inner.quantumWires)
      (extension : WorkspacePrefix ctx inner),
      ReferenceNatural (body cells distinct lift separated innerSame extension) environment) :
    ReferenceNatural
      (withCellsWithQuantumWiresFrom (model := .quantum gates oracles operations services)
        transport same shapes body) environment := by
  apply withCellsWithQuantumWiresFrom_property
    (model := .quantum gates oracles operations services) transport same shapes body
    (fun {_} _ _ code => ReferenceNatural code environment)
  · intro inner lift innerSame key shape fresh code available
    exact ReferenceNatural.workspace environment key shape fresh code available
  · exact bodyNatural

/-- The literal identity-based allocator consumes the same actual callback laws. -/
private lemma withCellsWithQuantumWires_reference_natural
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport ctx inner) → cells.TransportSeparated lift →
      ctx.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit (.quantum gates oracles operations services) inner inner)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (bodyNatural : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (lift : Transport ctx inner)
      (separated : cells.TransportSeparated lift)
      (innerSame : ctx.quantumWires = inner.quantumWires)
      (extension : WorkspacePrefix ctx inner),
      ReferenceNatural (body cells distinct lift separated innerSame extension) environment) :
    ReferenceNatural
      (withCellsWithQuantumWires (model := .quantum gates oracles operations services)
        ctx shapes body) environment := by
  exact withCellsWithQuantumWiresFrom_reference_natural (Transport.id ctx) rfl
    shapes body environment bodyNatural

end

end QuantumAlg.Execution.ClassicalWorkspace
