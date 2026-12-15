/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Input
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Separation
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.OriginalRecord
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Resources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Original.Readout.Scope

/-! # The real lexical child uses the proved paid preparation, retry cells and physical readout -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace RetryController

noncomputable section

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth) {inner : RuntimeCtx .quantum}
    (cells : Cells inner (controlShapes geometry ++ retryShapes geometry))
    (distinct : cells.Distinct) (lift : Transport (resultContext geometry G) inner)
    (same : (resultContext geometry G).quantumWires = inner.quantumWires)
    (extension : WorkspacePrefix (resultContext geometry G) inner)

private abbrev loadedScope : ScopedRounds geometry G inner :=
  scopedRoundsAt geometry G fits cells distinct lift same extension


private lemma scopedRoundsAt_count_ref :
    let current := loadedScope geometry G fits cells distinct lift same extension
    current.reads.count = .storage current.retry.count.toCStorageRef := rfl

private lemma scopedRoundsAt_retry_distinct :
    let current := loadedScope geometry G fits cells distinct lift same extension
    current.retry.keys.Nodup := by
  let parts := Cells.Partition.split (controlShapes geometry) cells
  have distinctPart := (Cells.Partition.split_distinct (controlShapes geometry) cells distinct).2
  exact frameOfCells_distinct parts.2 distinctPart

private lemma scopedRoundsAt_borrowed_inputs :
    let current := loadedScope geometry G fits cells distinct lift same extension
    current.inputs = (resultInputs geometry G).lift lift := by
  let carry := RetainedCells.transport (measured geometry G) (resultShapes geometry)
  change (readoutInputs geometry G (capacity geometry)).lift (carry.compose lift) =
    ((readoutInputs geometry G (capacity geometry)).lift carry).lift lift
  let original := readoutInputs geometry G (capacity geometry)
  exact congrArg₂ (fun order pair =>
    (⟨order, pair.1, pair.2⟩ : Inputs geometry G inner))
    (Transport.liftInput_compose carry lift original.order)
    (congrArg₂ Prod.mk (Transport.liftInput_compose carry lift original.generator)
      (Transport.liftInput_compose carry lift original.target))

/-- The executable child uses the original native preparation matrix on each admitted Store. -/
lemma scopedRoundsAt_prepare_record
    {N : Nat} (positive : 0 < N) (within : N < 2 ^ (geometry.orderWidth + 1))
    (environment : (geometry.model G).Environment) :
    let current := loadedScope geometry G fits cells distinct lift same extension
    ∃ path : Store inner → (current.preparation).Path,
      Circuit.HasStoreUnitaryRecordOn
        (fun store => (store.read current.inputs.order).toNat = N)
        current.preparation (fun store => (store, path store))
        (fun _ => sourcePreparation current.same positive within fits environment.quantum)
        environment := by
  let current := loadedScope geometry G fits cells distinct lift same extension
  let before := ownedWorkspacePrefix extension ++
    (RetainedCells.entryPrefix (measured geometry G) (resultShapes geometry) ++
      readoutPrefix geometry G (capacity geometry))
  let after := (inputContext geometry G).entries
  have owned : inner.entries = before ++ .ownedLayout ⟨3⟩ geometry.layout :: after :=
    extension.preservesEntry _ _ _ (result_entries geometry G)
  exact prepareOwned_original_store_record geometry G before after ⟨3⟩ owned
    current.inputs.order fits current.same environment positive within

/-- The actual child uses the same canonical physical exponents and paired result cells. -/
lemma scopedRoundsAt_readouts (slot : Fin (capacity geometry)) :
    let current := loadedScope geometry G fits cells distinct lift same extension
    let readoutTransport := (RetainedCells.transport (measured geometry G)
      (resultShapes geometry)).compose lift
    let destinations := liftedSampleCell geometry G (capacity geometry) readoutTransport slot
    List.ofFn (current.readouts slot) = List.ofFn (nativeReadout geometry current.same
      destinations) ∧ current.samples slot = nativeSample geometry destinations := by
  let carry := (RetainedCells.transport (measured geometry G) (resultShapes geometry)).compose lift
  let retained := RetainedCells.context_quantumWires (measured geometry G) (resultShapes geometry)
  let sameLayout := quantumLayout_wires_of_quantumWires (retained.symm.trans same)
  exact ⟨liftedSample_readouts geometry G (capacity geometry) carry sameLayout slot,
    liftedSample_reads geometry G (capacity geometry) carry slot⟩

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
