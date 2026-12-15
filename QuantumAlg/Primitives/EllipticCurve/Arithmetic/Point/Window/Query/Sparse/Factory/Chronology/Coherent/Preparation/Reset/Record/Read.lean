/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.ZeroRecord
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record
import all QuantumAlg.Core.Execution.Store.Read

/-! # The actual supported reset path changes its scratch and retains each original result cell -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma read_after_record_updates {Record Value : Type} (read : Record → Value)
    (updates : List (Record → Record))
    (kept : ∀ operation ∈ updates, ∀ entry, read (operation entry) = read entry)
    (entry : Record) :
    read (updates.foldl (fun state operation => operation state) entry) = read entry := by
  induction updates generalizing entry with
  | nil => rfl
  | cons first rest tail =>
      exact (tail (fun update input => kept update (List.mem_cons_of_mem first input))
        (first entry)).trans (kept first List.mem_cons_self entry)

private lemma chronological_zero_record_read {ctx : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports ctx total active) (scratch : CWriteRef ctx (.finite 2))
    (services : ClassicalOracleModel) {shape : CShape} (observed : CInputRef ctx shape)
    (free : scratch.key ∉ observed.storageKeys) (store : Store ctx) :
    ((chronologicalZeroResetRecord ports scratch services store).1).read observed =
      store.read observed := by
  unfold chronologicalZeroResetRecord
  rw [Circuit.forRangeStoreRecord_store]
  refine read_after_record_updates
    (fun input : Store ctx => input.read observed) _ ?_ store
  intro operation found input
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp found
  let output := QubitReadouts.outputAt _ (ports.qubits index) scratch
  have key : output.key = scratch.key := QubitReadouts.outputAt_key _ (ports.qubits index) scratch
  exact Store.read_write_of_not_mem_storageKeys input output (.finite 0) observed
    (fun touched => free (key ▸ touched))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
