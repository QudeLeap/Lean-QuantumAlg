/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum

/-!
# Static structural data from an actual classical allocator continuation

One frame groups the existing cells, their separation, original storage
transport and complete physical wire record. The prefix names the exact
lexical parent. This descriptor contains no state, arithmetic interpretation,
instruction, action law or resource bound.
-/

namespace QuantumAlg.Execution.ClassicalWorkspace

/-- Exactly the structural arguments supplied by one real allocator callback. -/
public structure QuantumAllocationFrame {kind : ProblemKind}
    (outer parent inner : RuntimeCtx kind) (shapes : List CShape) where
  /-- The actual allocated storage cells with their existing roles and shapes. -/
  cells : Cells inner shapes
  /-- Those actual cells have distinct storage identities. -/
  distinct : cells.Distinct
  /-- Original storage references keep their identities and ownership roles. -/
  transport : Transport outer inner
  /-- No newly allocated cell overlaps an original transported reference. -/
  separated : cells.TransportSeparated transport
  /-- The complete ordered physical quantum wire record is unchanged. -/
  same : outer.quantumWires = inner.quantumWires
  /-- All entries of the immediate lexical parent remain literally in place. -/
  extension : WorkspacePrefix parent inner

namespace QuantumAllocationFrame

/-- The actual ordered wires give the same physical-layout placement equality. -/
public lemma layoutWires {kind : ProblemKind} {outer parent inner : RuntimeCtx kind}
    {shapes : List CShape} (frame : QuantumAllocationFrame outer parent inner shapes) :
    outer.quantumLayout.wires = inner.quantumLayout.wires :=
  quantumLayout_wires_of_quantumWires frame.same

end QuantumAllocationFrame
end QuantumAlg.Execution.ClassicalWorkspace
