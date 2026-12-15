/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Native.Restoration
import all QuantumAlg.Core.Execution.Classical.Composition.Restoration
import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Resources

/-! # Actual paid native forward and fresh reverse with full chronological CQ restoration -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.NativePair

noncomputable section

open QuantumAlg EncodedBit Execution

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable {Data : Type} (encoding : BinaryLabelEncoding Data)
  (physical : QubitLayout encoding.width)
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
  {count : Nat} (inputs : Fin count → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)
  (chunks : List (StoredNative.Chunk encoding count))

/-- Both directions really execute their own source copies, native arms and scratch clears. -/
def code (allowAllocation : Bool := true) :
    Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  .seq (StoredNative.code (allowAllocation := allowAllocation)
      physical same inputs scratch chunks)
    (StoredNative.code (allowAllocation := allowAllocation)
      physical same inputs scratch (StoredNative.reverseChunks chunks))

/-- The second real record reads the actual returned first Store and retains both paths. -/
def record (store : Store ctx) (allowAllocation : Bool := true) :
    Store ctx × (code (services := services) encoding physical same inputs scratch chunks
      allowAllocation).Path :=
  Circuit.sequenceStoreRecord
    (StoredNative.code (allowAllocation := allowAllocation) physical same inputs scratch chunks)
    (StoredNative.code (allowAllocation := allowAllocation)
      physical same inputs scratch (StoredNative.reverseChunks chunks))
    (StoredNative.record (allowAllocation := allowAllocation) (services := services)
      physical same inputs scratch chunks)
    (StoredNative.record (allowAllocation := allowAllocation) (services := services)
      physical same inputs scratch (StoredNative.reverseChunks chunks)) store

/-- Actual scratch/source separation and total encoding derive operator cancellation internally.
The entire quantum/reference block is restored, while both real Store updates and paths remain. -/
lemma native_paid_pair_execute (onto : Function.Surjective encoding.encode)
    (separate : ∀ index, scratch.key ∉ (inputs index).storageKeys)
    (environment : (StoredBits.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (allowAllocation : Bool := true) :
    (code (services := services) encoding physical same inputs scratch chunks
        allowAllocation).execute
        environment Reference state =
      state.mapClassical (fun entry =>
        let result := record (services := services) encoding physical same inputs scratch chunks
          entry.1 allowAllocation
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact Circuit.execute_sequenceStoreUnitaryRecord_identity
    (StoredNative.code (allowAllocation := allowAllocation) physical same inputs scratch chunks)
    (StoredNative.code (allowAllocation := allowAllocation)
      physical same inputs scratch (StoredNative.reverseChunks chunks))
    (StoredNative.record (allowAllocation := allowAllocation) (services := services)
      physical same inputs scratch chunks)
    (StoredNative.record (allowAllocation := allowAllocation) (services := services)
      physical same inputs scratch (StoredNative.reverseChunks chunks))
    (fun store => StoredNative.operator (allowAllocation := allowAllocation) (services := services)
      physical same inputs scratch chunks store environment.quantum)
    (fun store => StoredNative.operator (allowAllocation := allowAllocation) (services := services)
      physical same inputs scratch (StoredNative.reverseChunks chunks) store environment.quantum)
    environment
    (fun reference _ _ initial => StoredNative.code_execute (allowAllocation := allowAllocation)
      physical same inputs scratch chunks environment reference initial)
    (fun reference _ _ initial => StoredNative.code_execute (allowAllocation := allowAllocation)
      physical same inputs scratch (StoredNative.reverseChunks chunks)
      environment reference initial)
    (fun store => NativeReverse.paid_reverse_operator encoding onto physical same inputs scratch
      chunks store separate environment.quantum allowAllocation) Reference state

/-- Both actual schedules pay every optional copy and both clears on every complete path. -/
lemma native_paid_pair_classical_weight (allowAllocation : Bool)
    (path : (code (services := services) encoding physical same inputs scratch chunks
      allowAllocation).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code (services := services) encoding physical same inputs scratch chunks
        allowAllocation).resourcePool path) = 6 * StoredNative.optionalCount chunks := by
  unfold code at path ⊢
  rw [StoredWordInput.classicalWeight_seq (allowAllocation := allowAllocation),
    StoredNative.code_classical_weight (allowAllocation := allowAllocation),
    StoredNative.code_classical_weight (allowAllocation := allowAllocation),
    StoredNative.optionalCount_reverse]
  omega

end

end Inversion.Runtime.NativePair

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
