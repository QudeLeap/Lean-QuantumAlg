/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source.Kernel
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Support
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Readout
import all QuantumAlg.Core.Execution.Reference.Observation

/-!
# Actual next-batch draw with the borrowed modulus

The existing source and parameter slots receive the original uniform draw.
The real borrowed modulus and separated prior reads survive both paid writes.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Declared.Batch ShorStyle.Canonical.Sampler

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

private lemma liftedSamples_key {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {shape : CShape} (width : Nat) (ref : CWriteRef ctx shape) (count : Nat) :
    (Native.Batch.Slots.liftSamples width ref count).key = ref.key := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih

private lemma parameter_source_ne :
    (parameterRef base noQuantum N).key ≠
      (sourceRef base noQuantum N).key := by
  intro same
  have parameterKey := (underBank_key base noQuantum N
    (Native.Batch.Slots.liftWrite N
      (ShorStyle.Canonical.Sampler.Retained.parameterRef base N))).trans
      (liftedSamples_key (measurementBits N)
        (ShorStyle.Canonical.Sampler.Retained.parameterRef base N) 16)
  have sourceKey := (underBank_key base noQuantum N
    (Native.Batch.Slots.liftWrite N
      (ShorStyle.Canonical.Sampler.Retained.sampleRef base N))).trans
      (liftedSamples_key (measurementBits N)
        (ShorStyle.Canonical.Sampler.Retained.sampleRef base N) 16)
  exact ShorStyle.Canonical.Sampler.Retained.samplerRetained_parameter_key_ne_sample base N
    ((parameterKey.symm.trans same).trans sourceKey)

/-- Every positive actual redraw record supplies both operands for the reused bank. -/
lemma batchRedraw_admitted {Reference : Register} {History : Type} [Fintype History]
    (state : State (Batch.context base noQuantum N) Reference ((model N).HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (bankModulus base noQuantum N modulus)).toNat = N) :
    ∀ entry, 0 < (((batchRedraw base noQuantum N modulus).execute
      (sourceEnvironment input) Reference state).block entry).mass →
      batchAdmitted base noQuantum N modulus input entry.1 := by
  intro entry positive
  apply (batchAdmitted_values base noQuantum N modulus input entry.1).mpr
  exact StoredSource.draw_supported (paidOracle N) N (bankModulus base noQuantum N modulus)
    (parameterRef base noQuantum N) input (sourceRef base noQuantum N)
    (caller_source_separated base noQuantum N modulus)
    (caller_parameter_separated base noQuantum N modulus)
    (sourceEnvironment input) Reference state admitted entry positive

/-- The original real redraw has the same joint source law for every separated caller read. -/
lemma batchRedraw_frame_reference {shape : CShape}
    (observed : CInputRef (Batch.context base noQuantum N) shape)
    (separated : RedrawSeparated base noQuantum N observed)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Batch.context base noQuantum N) Reference ((model N).HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (bankModulus base noQuantum N modulus)).toNat = N)
    (weight : shape.Value → (ParameterShape N).Value →
      (CShape.bits (residueSamplingBits N)).Value → ℂ)
    (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((batchRedraw base noQuantum N modulus).execute (sourceEnvironment input) Reference state)
      (fun entry _ => weight (entry.1.read observed)
        (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef))
        (entry.1.read (.storage (sourceRef base noQuantum N).toCStorageRef)))
      leftRef rightRef =
    ExecutionState.referenceFiberSum state
      (fun entry _ => ∑ value : Fin (2 ^ residueSamplingBits N),
        (((2 ^ residueSamplingBits N : Nat) : ℝ)⁻¹ : ℂ) *
          weight (entry.1.read observed) (parameterValue input value)
            (.bits (PackedSample.storedBits value))) leftRef rightRef := by
  let parameterCell := parameterRef base noQuantum N
  let sourceCell := sourceRef base noQuantum N
  let observe := fun store : Store (Batch.context base noQuantum N) =>
    weight (store.read observed) (store.read (.storage parameterCell.toCStorageRef))
      (store.read (.storage sourceCell.toCStorageRef))
  refine (StoredSource.draw_reference_kernel (paidOracle N) N (bankModulus base noQuantum N modulus)
    parameterCell input sourceCell (caller_source_separated base noQuantum N modulus)
    (sourceEnvironment input) state admitted observe leftRef rightRef).trans ?_
  apply congrArg (fun read => ExecutionState.referenceFiberSum state read leftRef rightRef)
  funext entry basis
  unfold StoredSource.sourceKernel
  apply Finset.sum_congr rfl
  intro value _
  apply congrArg (fun saved : ℂ => (((2 ^ residueSamplingBits N : Nat) : ℝ)⁻¹ : ℂ) * saved)
  let written := entry.1.write sourceCell (.bits (PackedSample.storedBits value))
  let packed := written.write parameterCell (parameterValue input value)
  change observe packed = _
  unfold observe
  have oldRead : packed.read observed = entry.1.read observed :=
    (Store.read_write_of_not_mem_storageKeys written parameterCell _ observed
      separated.parameter).trans (Store.read_write_of_not_mem_storageKeys entry.1 sourceCell _
        observed separated.source)
  have parameterRead := Store.read_write_same written parameterCell (parameterValue input value)
  have sourceRead : packed.read (.storage sourceCell.toCStorageRef) =
      .bits (PackedSample.storedBits value) :=
    (Store.read_write_other written parameterCell sourceCell.toCStorageRef _
      (parameter_source_ne base noQuantum N)).trans (Store.read_write_same entry.1 sourceCell _)
  rw [oldRead]
  exact congrArg₂ _ parameterRead sourceRead

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
