/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.Accounting.Context.Bank
public import QuantumAlg.Core.Execution.Context.Bank
import all QuantumAlg.Core.Base.Accounting.Context.Bank
import all QuantumAlg.Core.Execution.Context.Bank

/-!
# Distinct qubit targets inside one actual owned entry

The target extends the existing runtime bank fact with selected positions and
qubit dimensions. Unselected systems and every other runtime entry remain
present. Workspace transport preserves the same original owned entry.
-/

namespace QuantumAlg

open Execution.ClassicalWorkspace

namespace Gate.ClassicalMask

/-- Structural placement of distinct qubits inside the actual complete owned bank. -/
public structure OwnedTarget (ctx : RuntimeCtx .quantum) (width : Nat)
    extends OwnedBank ctx where
  /-- Logical target indices map injectively into the original physical bank. -/
  position : Fin width ↪ Fin count
  /-- Every selected original physical system is a qubit. -/
  qubit : ∀ index, (layout.wire (position index)).dimension = 2

end Gate.ClassicalMask

namespace OwnedBank

/-- Select distinct physical qubits from this same original owned entry. -/
public def target {ctx : RuntimeCtx .quantum} {width : Nat} (bank : OwnedBank ctx)
    (positions : Fin width ↪ Fin bank.count)
    (qubits : ∀ index, (bank.layout.wire (positions index)).dimension = 2) :
    Gate.ClassicalMask.OwnedTarget ctx width where
  toOwnedBank := bank
  position := positions
  qubit := qubits

end OwnedBank

namespace Gate.ClassicalMask.OwnedTarget

/-- The actual allocator prefix preserves the complete bank and selected target positions. -/
public def underPrefix {outer inner : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget outer width) (extension : WorkspacePrefix outer inner) :
    OwnedTarget inner width where
  toOwnedBank := target.toOwnedBank.underPrefix extension
  position := target.position
  qubit := target.qubit

/-- One real classical workspace leaves the same original owned entry intact. -/
public def underWorkspace {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (key : StorageKey) (shape : CShape)
    (fresh : key ∉ ctx.keys) : OwnedTarget (ctx.addWorkspace key shape fresh) width :=
  target.underPrefix ((WorkspacePrefix.refl ctx).underWorkspace key shape fresh)

end Gate.ClassicalMask.OwnedTarget

end QuantumAlg
