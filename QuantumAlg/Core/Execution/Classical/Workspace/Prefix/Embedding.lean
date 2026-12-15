/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Classical.Workspace.Prefix
public import QuantumAlg.Core.Base.Accounting.Context.Embedding.Construction
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.Context.Embedding.Construction

/-!
# Physical placement through an actual classical workspace prefix

Every original entry retains its key, role and physical systems. All new
classical workspace cells form the complete resident complement. This is
placement data for existing fixed-context children, with no new instruction
or allocation permission.
-/

namespace QuantumAlg.Execution.ClassicalWorkspace.WorkspacePrefix

variable {kind : ProblemKind} {outer inner : RuntimeCtx kind}

private def addedEntries (extension : WorkspacePrefix outer inner) :
    List (RuntimeEntry kind) :=
  extension.cells.map (fun cell => .storage cell.1 .workspace cell.2)

private lemma addedEntries_wires (extension : WorkspacePrefix outer inner) :
    (addedEntries extension).flatMap RuntimeEntry.quantumWires = [] := by
  simp [addedEntries, List.flatMap_map, RuntimeEntry.quantumWires]

private lemma combined_keys (extension : WorkspacePrefix outer inner) :
    ((addedEntries extension).map RuntimeEntry.key ++ outer.keys).Nodup := by
  have actual := inner.keysNodup
  rw [extension.entries, List.map_append] at actual
  exact actual

/-- The full additional resident frame contains exactly the real new work cells. -/
public def residentFrame (extension : WorkspacePrefix outer inner) : RuntimeCtx kind :=
  RuntimeCtx.ofEntries (addedEntries extension)
    (List.Nodup.of_append_left (combined_keys extension)) (by
      rw [addedEntries_wires]
      exact List.nodup_nil)

/-- The complete new classical frame contains no quantum systems. -/
public lemma residentFrame_quantumWires (extension : WorkspacePrefix outer inner) :
    extension.residentFrame.quantumWires = [] :=
  addedEntries_wires extension

private lemma residentFrame_separate (extension : WorkspacePrefix outer inner) :
    RuntimeCtx.StorageDisjoint outer extension.residentFrame := by
  apply (RuntimeCtx.storageDisjoint_iff_listDisjoint _ _).mpr
  constructor
  · exact (List.disjoint_of_nodup_append (combined_keys extension)).symm
  · simp only [RuntimeCtx.physicalIdx, residentFrame_quantumWires, List.map_nil]
    exact List.disjoint_nil_right _

/-- Place an unchanged fixed-context child under all actual lexical work cells. -/
public def contextEmbedding (extension : WorkspacePrefix outer inner) :
    ContextEmbedding outer inner where
  keys := Function.Embedding.refl _
  physical := Function.Embedding.refl _
  frame := extension.residentFrame
  separate := by
    rw [runtimeCtx_relabel_refl]
    exact residentFrame_separate extension
  covers := by
    change ((outer.relabel _ _).entries ++ (residentFrame extension).entries).Perm inner.entries
    rw [runtimeCtx_relabel_refl, extension.entries]
    exact List.perm_append_comm

/-- A workspace prefix preserves the original complete ordered quantum wire record. -/
public lemma quantumWires (extension : WorkspacePrefix outer inner) :
    inner.quantumWires = outer.quantumWires := by
  change inner.entries.flatMap RuntimeEntry.quantumWires = _
  rw [extension.entries, List.flatMap_append]
  change (addedEntries extension).flatMap RuntimeEntry.quantumWires ++ _ = _
  rw [addedEntries_wires, List.nil_append]

end QuantumAlg.Execution.ClassicalWorkspace.WorkspacePrefix
