/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Sample.Separation
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Selected.Law
import all QuantumAlg.Core.Execution.Measurement.Fibers

/-! # Exact terminal indicator and conditional product for chronological EH outcomes -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (input : Input N)

/-- The exact joint event reads the actual chronological sample cells. -/
def terminalIndicator (count : Nat) (indices : Fin count → Fin 16)
    (outcomes : Fin count → Fin (measurementBits N) → Bool)
    (store : Store (context base noQuantum N)) : ℂ :=
  ∏ index : Fin count,
    if store.read (.storage (terminalRef base noQuantum N (indices index)).toCStorageRef) =
      CShape.Value.bits (outcomes index) then 1 else 0

private def conditionalProduct (count : Nat)
    (outcomes : Fin count → Fin (measurementBits N) → Bool)
    (parameter : (ParameterShape N).Value) : ℂ :=
  ∏ index : Fin count, Declared.sourceWeight N input parameter (outcomes index)

private lemma conditionalProduct_step (count : Nat)
    (outcomes : Fin (count + 1) → Fin (measurementBits N) → Bool)
    (parameter : (ParameterShape N).Value) (weight : ℂ) :
    (weight * conditionalProduct N input count
      (fun index => outcomes index.succ) parameter) *
      Declared.sourceWeight N input parameter (outcomes 0) =
        weight * conditionalProduct N input (count + 1) outcomes parameter := by
  unfold conditionalProduct
  rw [Fin.prod_univ_succ]
  ring

private lemma conditionalProduct_read_step {shape : CShape}
    (observed : CInputRef (context base noQuantum N) shape)
    (weight : (ParameterShape N).Value → shape.Value → ℂ) (count : Nat)
    (outcomes : Fin (count + 1) → Fin (measurementBits N) → Bool)
    (store : Store (context base noQuantum N)) :
    (weight (store.read (.storage (parameterRef base noQuantum N).toCStorageRef))
      (store.read observed) * conditionalProduct N input count
        (fun index => outcomes index.succ)
        (store.read (.storage (parameterRef base noQuantum N).toCStorageRef))) *
      Declared.sourceWeight N input
        (store.read (Native.liftInput (storageContext base N)
          (storage_empty base noQuantum N) N (parameter base N))) (outcomes 0) =
      weight (store.read (.storage (parameterRef base noQuantum N).toCStorageRef))
        (store.read observed) * conditionalProduct N input (count + 1) outcomes
          (store.read (.storage (parameterRef base noQuantum N).toCStorageRef)) := by
  rw [parameter_read base noQuantum N]
  exact conditionalProduct_step N input count outcomes
    (store.read (.storage (parameterRef base noQuantum N).toCStorageRef))
    (weight (store.read (.storage (parameterRef base noQuantum N).toCStorageRef))
      (store.read observed))

private lemma reference_congr {Reference : Register} {History : Type} [Fintype History]
    (state : State (context base noQuantum N) Reference History)
    (first second : Store (context base noQuantum N) → ℂ)
    (equal : ∀ store, first store = second store) (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum state (fun entry _ => first entry.1) leftRef rightRef =
      ExecutionState.referenceFiberSum state (fun entry _ => second entry.1) leftRef rightRef :=
  congrArg (fun observe : Store (context base noQuantum N) → ℂ =>
    ExecutionState.referenceFiberSum state (fun entry _ => observe entry.1) leftRef rightRef)
      (funext equal)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch
