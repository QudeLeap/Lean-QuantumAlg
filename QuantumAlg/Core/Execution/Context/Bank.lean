/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.Accounting.Context.Bank
public import QuantumAlg.Core.Execution.Classical.Workspace.Prefix
import all QuantumAlg.Core.Base.Accounting.Context.Bank
import all QuantumAlg.Core.Execution.Classical.Workspace.Prefix

/-!
# Original quantum-bank ownership through a real workspace prefix

The allocator's actual entry equation transports the original owned bank.
The unchanged ordered layout and entry role are retained independently of
which gates or algorithm later consume the context.
-/

namespace QuantumAlg.OwnedBank

open Execution.ClassicalWorkspace

/-- The actual lexical allocator retains the same complete original owned entry. -/
public def underPrefix {outer inner : RuntimeCtx .quantum}
    (bank : OwnedBank outer) (extension : WorkspacePrefix outer inner) : OwnedBank inner :=
  bank.underEntries
    (extension.cells.map fun cell => RuntimeEntry.storage cell.1 .workspace cell.2)
    extension.entries

end QuantumAlg.OwnedBank
