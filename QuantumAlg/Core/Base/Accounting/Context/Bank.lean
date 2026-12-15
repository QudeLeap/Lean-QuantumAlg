/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.Context

/-!
# One actual owned bank and its complete runtime entry

The descriptor records one complete owned entry and its order in the live
runtime context. Actual entry extensions preserve its physical layout,
storage identity and ownership role.
-/

namespace QuantumAlg

/-- The complete existing owned entry and its position in the actual runtime context. -/
public structure OwnedBank (ctx : RuntimeCtx .quantum) where
  /-- Actual entries before this original bank. -/
  before : List (RuntimeEntry .quantum)
  /-- Actual entries after this original bank. -/
  after : List (RuntimeEntry .quantum)
  /-- Original storage identity of the bank. -/
  key : StorageKey
  /-- Number of physical systems in the complete bank. -/
  count : Nat
  /-- Actual ordered physical identities and dimensions. -/
  layout : QuantumLayout count
  /-- The real context contains this complete entry, including its ownership tag. -/
  entries : ctx.entries = before ++ .ownedLayout key layout :: after

namespace OwnedBank

/-- Exact entry-prefix evidence retains this same bank even when new cells have retained roles. -/
public def underEntries {outer inner : RuntimeCtx .quantum}
    (bank : OwnedBank outer) (addedEntries : List (RuntimeEntry .quantum))
    (extension : inner.entries = addedEntries ++ outer.entries) : OwnedBank inner where
  before := addedEntries ++ bank.before
  after := bank.after
  key := bank.key
  count := bank.count
  layout := bank.layout
  entries := by rw [extension, bank.entries, List.append_assoc]

/-- A real retained-cell extension keeps its role and the original complete owned entry. -/
public def underRetained {ctx : RuntimeCtx .quantum} (bank : OwnedBank ctx)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys) :
    OwnedBank (ctx.addRetained key shape fresh) :=
  bank.underEntries [.storage key .retained shape] rfl

/-- The actual owned-layout preparation postcontext contains precisely its new head bank. -/
public def prepared (ctx : RuntimeCtx .quantum) (key : StorageKey) {count : Nat}
    (layout : QuantumLayout count) (fresh : key ∉ ctx.keys)
    (disjoint : List.Disjoint layout.identities ctx.physicalIdx) :
    OwnedBank (ctx.addOwnedLayout key layout fresh disjoint) where
  before := []
  after := ctx.entries
  key := key
  count := count
  layout := layout
  entries := rfl

end OwnedBank

end QuantumAlg
