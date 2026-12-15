/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Measurement.Cells
public import QuantumAlg.Core.Base.Accounting.Context.Bank
import all QuantumAlg.Core.Execution.Measurement.Cells
import all QuantumAlg.Core.Base.Accounting.Context.Bank

/-!
# Existing owned banks beneath retained measurement cells

The finite outcome cells form an actual retained prefix. The descriptor below
keeps the original complete quantum entry, its layout, and its ownership role.
It introduces no allocation beyond the measurement cells already present.
-/

namespace QuantumAlg.Execution.MeasurementCells

/-- The actual retained entries added by the finite measurement-cell context. -/
public def retainedEntries {kind : ProblemKind} (ctx : RuntimeCtx kind) (dimension : ℕ+) :
    Nat → List (RuntimeEntry kind)
  | 0 => []
  | count + 1 =>
      .storage (context ctx dimension count).canonicalFreshKey .retained (.finite dimension) ::
        retainedEntries ctx dimension count

/-- All original entries remain in their original order below the real retained prefix. -/
public lemma context_entries {kind : ProblemKind} (ctx : RuntimeCtx kind)
    (dimension : ℕ+) (count : Nat) :
    (context ctx dimension count).entries = retainedEntries ctx dimension count ++ ctx.entries :=
      by
  induction count with
  | zero => rfl
  | succ count ih =>
      change RuntimeEntry.storage _ _ _ :: (context ctx dimension count).entries =
        RuntimeEntry.storage _ _ _ :: (retainedEntries ctx dimension count ++ ctx.entries)
      rw [ih]

/-- Retained finite measurement cells preserve the same original complete owned bank. -/
public def ownedBank {ctx : RuntimeCtx .quantum} (bank : OwnedBank ctx)
    (dimension : ℕ+) (count : Nat) : OwnedBank (context ctx dimension count) :=
  bank.underEntries (retainedEntries ctx dimension count) (context_entries ctx dimension count)

end QuantumAlg.Execution.MeasurementCells
