/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.Context

/-!
# Exact classical workspace prefixes of an existing context

The descriptor records only actual workspace keys and shapes, followed by the
original complete entry list. It preserves every original entry's constructor,
ownership, grouping and physical record. It grants no instruction, state
transition or resource bound. The existing allocator constructs this evidence
along its actual nested workspace scopes.
-/

namespace QuantumAlg.Execution.ClassicalWorkspace

/-- The original context remains literally after a finite list of classical workspaces. -/
public structure WorkspacePrefix {kind : ProblemKind} (outer inner : RuntimeCtx kind) where
  /-- New workspace entries in their actual inner-to-outer stack order. -/
  cells : List (StorageKey × CShape)
  /-- Every added entry is classical workspace; every original entry is retained literally. -/
  entries : inner.entries =
    cells.map (fun cell => RuntimeEntry.storage cell.1 .workspace cell.2) ++ outer.entries

namespace WorkspacePrefix

/-- Before allocation the entry extension is empty. -/
public def refl {kind : ProblemKind} (ctx : RuntimeCtx kind) : WorkspacePrefix ctx ctx where
  cells := []
  entries := rfl

/-- One actual lexical workspace is the new head of the same structural extension. -/
public def underWorkspace {kind : ProblemKind} {outer inner : RuntimeCtx kind}
    (extension : WorkspacePrefix outer inner) (key : StorageKey) (shape : CShape)
    (fresh : key ∉ inner.keys) : WorkspacePrefix outer (inner.addWorkspace key shape fresh) where
  cells := (key, shape) :: extension.cells
  entries := by
    change RuntimeEntry.storage (kind := kind) key .workspace shape :: inner.entries =
      RuntimeEntry.storage (kind := kind) key .workspace shape ::
        (extension.cells.map (fun cell => RuntimeEntry.storage cell.1 .workspace cell.2) ++
          outer.entries)
    rw [extension.entries]

/-- Consecutive actual allocation scopes concatenate their entry stacks in execution order. -/
public def trans {kind : ProblemKind} {outer middle inner : RuntimeCtx kind}
    (first : WorkspacePrefix outer middle) (second : WorkspacePrefix middle inner) :
    WorkspacePrefix outer inner where
  cells := second.cells ++ first.cells
  entries := by
    rw [second.entries, first.entries, List.map_append, List.append_assoc]

/-- A named original entry retains its whole constructor and all surrounding original entries. -/
public lemma preservesEntry {kind : ProblemKind} {outer inner : RuntimeCtx kind}
    (extension : WorkspacePrefix outer inner) (before after : List (RuntimeEntry kind))
    (entry : RuntimeEntry kind) (present : outer.entries = before ++ entry :: after) :
    inner.entries =
      (extension.cells.map (fun cell => RuntimeEntry.storage cell.1 .workspace cell.2) ++
        before) ++ entry :: after := by
  rw [extension.entries, present, List.append_assoc]

end WorkspacePrefix

end QuantumAlg.Execution.ClassicalWorkspace
