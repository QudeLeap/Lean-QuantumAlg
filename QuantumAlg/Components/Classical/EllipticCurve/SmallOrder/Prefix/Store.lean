/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Prefix
import all QuantumAlg.Core.Execution.Store.Read
import all QuantumAlg.Core.Execution.Borrowed.Classical

/-!
# Actual retained stores of the small-order prefix

Both retained cells are distinct from every caller operand. The optional
result starts absent through its real allocation, and the paid decision can
change only its fresh flag. These statements concern the complete Store.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Prefix

open Execution

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {capacity : Nat}

/-- The complete store produced by the two actual retained allocations. -/
def preparedStore (capacity : Nat) (store : Store ctx) : Store (post ctx capacity) :=
  let inner := resultCtx ctx capacity
  (store.pushRetained ctx.canonicalFreshKey (outputShape capacity)
    ctx.canonicalFreshKey_fresh).pushRetained inner.canonicalFreshKey .bit
      inner.canonicalFreshKey_fresh

/-- Every original structural operand retains its complete input value. -/
lemma preparedStore_read {shape : CShape} (input : CInputRef ctx shape) (store : Store ctx) :
    (preparedStore capacity store).read (liftInput capacity input) = store.read input := by
  exact (Store.read_pushRetained_underRetained
    (store.pushRetained ctx.canonicalFreshKey (outputShape capacity) ctx.canonicalFreshKey_fresh)
    (resultCtx ctx capacity).canonicalFreshKey .bit
    (resultCtx ctx capacity).canonicalFreshKey_fresh
    (input.underRetained ctx.canonicalFreshKey (outputShape capacity)
      ctx.canonicalFreshKey_fresh)).trans
    (Store.read_pushRetained_underRetained store ctx.canonicalFreshKey (outputShape capacity)
      ctx.canonicalFreshKey_fresh input)

/-- The actual allocated result is initially absent. -/
lemma preparedStore_result (store : Store ctx) :
    (preparedStore capacity store).read (.storage (resultRef ctx capacity).toCStorageRef) =
      .optionNone := by
  exact (Store.read_pushRetained_underRetained
    (store.pushRetained ctx.canonicalFreshKey (outputShape capacity) ctx.canonicalFreshKey_fresh)
    (resultCtx ctx capacity).canonicalFreshKey .bit
    (resultCtx ctx capacity).canonicalFreshKey_fresh
    (.storage (CStorageRef.retainedHead ctx ctx.canonicalFreshKey (outputShape capacity)
      ctx.canonicalFreshKey_fresh))).trans
    (Store.read_pushRetained_head store ctx.canonicalFreshKey (outputShape capacity)
      ctx.canonicalFreshKey_fresh)

/-- The retained flag starts false before the paid decision overwrites it. -/
lemma preparedStore_flag (store : Store ctx) :
    (preparedStore capacity store).read (Cutoff.flagRead (flagRef ctx capacity)) = .bit false := by
  exact Store.read_pushRetained_head
    (store.pushRetained ctx.canonicalFreshKey (outputShape capacity) ctx.canonicalFreshKey_fresh)
    (resultCtx ctx capacity).canonicalFreshKey .bit
    (resultCtx ctx capacity).canonicalFreshKey_fresh

/-- The actual flag is fresh for every original structural operand. -/
lemma flag_not_mem_input {shape : CShape} (input : CInputRef ctx shape) :
    (flagRef ctx capacity).key ∉ (liftInput capacity input).storageKeys := by
  exact CInputRef.fresh_not_mem_storageKeys_underRetained
    (input.underRetained ctx.canonicalFreshKey (outputShape capacity)
      ctx.canonicalFreshKey_fresh) (resultCtx ctx capacity).canonicalFreshKey .bit
        (resultCtx ctx capacity).canonicalFreshKey_fresh

/-- Writing the actual decision preserves every complete caller operand. -/
lemma write_flag_read {shape : CShape} (input : CInputRef ctx shape)
    (store : Store (post ctx capacity)) (value : CShape.Value .bit) :
    (store.write (flagRef ctx capacity) value).read (liftInput capacity input) =
      store.read (liftInput capacity input) :=
  Store.read_write_of_not_mem_storageKeys store (flagRef ctx capacity) value
    (liftInput capacity input) (flag_not_mem_input input)

/-- Distinct allocations give distinct result and decision keys. -/
lemma result_key_ne_flag : (resultRef ctx capacity).key ≠ (flagRef ctx capacity).key := by
  change ctx.canonicalFreshKey ≠ (resultCtx ctx capacity).canonicalFreshKey
  intro same
  apply (resultCtx ctx capacity).canonicalFreshKey_fresh
  rw [← same]
  exact List.mem_cons_self

/-- The decision does not overwrite the previously allocated optional result. -/
lemma write_flag_result (store : Store (post ctx capacity)) (value : CShape.Value .bit) :
    (store.write (flagRef ctx capacity) value).read
        (.storage (resultRef ctx capacity).toCStorageRef) =
      store.read (.storage (resultRef ctx capacity).toCStorageRef) :=
  Store.read_write_other store (flagRef ctx capacity) (resultRef ctx capacity).toCStorageRef
    value (Ne.symm result_key_ne_flag)

/-- Packing a scalar preserves the actual paid decision for subsequent code. -/
lemma write_result_flag (store : Store (post ctx capacity))
    (value : CShape.Value (outputShape capacity)) :
    (store.write (resultRef ctx capacity) value).read (Cutoff.flagRead (flagRef ctx capacity)) =
      store.read (Cutoff.flagRead (flagRef ctx capacity)) :=
  Store.read_write_other store (resultRef ctx capacity) (flagRef ctx capacity).toCStorageRef
    value result_key_ne_flag

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Prefix
