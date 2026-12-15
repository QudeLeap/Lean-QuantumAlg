/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Load
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Native.Restoration
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Native.Pair

/-! # The actual fresh paid reverse restores the complete forward fragment's quantum operator -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open QuantumAlg EncodedBit Execution BinaryLabelEncoding
open MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

private lemma bool_encoding_total : Function.Surjective BinaryLabelEncoding.bool.encode := by
  intro label
  obtain ⟨value, rfl⟩ := finTwoEquiv.symm.surjective label
  refine ⟨value, ?_⟩
  cases value <;> rfl

private lemma history_encoding_total (n count : Nat) : Function.Surjective
    (MAU.Multiplication.RuntimeModulus.Bank.historyEncoding n count).encode := by
  induction count with
  | zero => exact fun value => ⟨value, rfl⟩
  | succ count ih =>
      exact Scanned.product_total _ _ ih (fun value => ⟨value, rfl⟩)

/-- The complete paid prefix has every actual source, workspace, suffix and dirty basis label. -/
lemma bank_encoding_total (w : Nat) :
    Function.Surjective (RuntimeBank.prefixEncoding w).encode := by
  have flags : Function.Surjective RuntimeWorkspace.flagsEncoding.encode :=
    Scanned.product_total _ _ bool_encoding_total
      (Scanned.product_total _ _ bool_encoding_total
        (Scanned.product_total _ _ bool_encoding_total bool_encoding_total))
  have workspace : Function.Surjective (RuntimeWorkspace.encoding w).encode :=
    Scanned.product_total _ _ (fun value => ⟨value, rfl⟩)
      (Scanned.product_total _ _ flags
        (Scanned.product_total _ _ (fun value => ⟨value, rfl⟩)
          (history_encoding_total (w + 1) w)))
  exact Scanned.product_total _ _ workspace (Window.encoding_surjective (w + 1))

variable {w width : Nat} (within : width ≤ w + 1)
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (input : CInputRef ctx (.unsignedWord (w + 1))) (scratch : CWriteRef ctx .bit)

/-- Every actual per-Store native operator cancels after the new reverse copies and clears. -/
lemma forward_backward_operator (store : Store ctx)
    (separate : scratch.key ∉ input.storageKeys)
    (environment : OracleModel.empty.Interpretation) (allowAllocation : Bool := true) :
    StoredNative.operator (allowAllocation := allowAllocation) (services := services)
        (QubitLayout.canonical _) sameWires (modulusInputs input) scratch
        (backwardChunks within)
        (StoredNative.record (allowAllocation := allowAllocation) (services := services)
          (QubitLayout.canonical _) sameWires (modulusInputs input) scratch
          (forwardChunks within) store).1 environment *
      StoredNative.operator (allowAllocation := allowAllocation) (services := services)
        (QubitLayout.canonical _) sameWires (modulusInputs input) scratch
        (forwardChunks within) store environment = 1 := by
  have sourceSeparate : ∀ index, scratch.key ∉ (modulusInputs input index).storageKeys :=
    fun _ => separate
  exact NativeReverse.paid_reverse_operator (RuntimeBank.prefixEncoding w) (bank_encoding_total w)
    (QubitLayout.canonical _) sameWires (modulusInputs input) scratch (forwardChunks within)
    store sourceSeparate environment allowAllocation

/-- Execute the actual forward followed by the actual new paid reverse, at the same Bool mode. -/
def pairCode (allowAllocation : Bool := true) :
    Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  .seq (forwardCode (allowAllocation := allowAllocation) within sameWires input scratch)
    (backwardCode (allowAllocation := allowAllocation) within sameWires input scratch)

/-- Chronological source copies and clears from both directions remain in the complete record. -/
def pairRecord (store : Store ctx) (allowAllocation : Bool := true) :
    Store ctx × (pairCode (services := services) within sameWires input scratch
      allowAllocation).Path :=
  Circuit.sequenceStoreRecord
    (forwardCode (allowAllocation := allowAllocation) within sameWires input scratch)
    (backwardCode (allowAllocation := allowAllocation) within sameWires input scratch)
    (StoredNative.record (allowAllocation := allowAllocation) (services := services)
      (QubitLayout.canonical _) sameWires (modulusInputs input) scratch (forwardChunks within))
    (StoredNative.record (allowAllocation := allowAllocation) (services := services)
      (QubitLayout.canonical _) sameWires (modulusInputs input) scratch (backwardChunks within))
    store

/-- The entire actual CQ quantum/reference block is restored, while all new paid histories and
real scratch updates remain. No initial scratch, active-control or clean-pool premise is used. -/
lemma pairCode_execute (environment : (StoredBits.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (separate : scratch.key ∉ input.storageKeys) (allowAllocation : Bool := true) :
    (pairCode (services := services) within sameWires input scratch allowAllocation).execute
        environment Reference state =
      state.mapClassical (fun entry =>
        let actual := pairRecord (services := services) within sameWires input scratch
          entry.1 allowAllocation
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  exact NativePair.native_paid_pair_execute (RuntimeBank.prefixEncoding w)
    (QubitLayout.canonical _) sameWires (modulusInputs input) scratch (forwardChunks within)
    (bank_encoding_total w) (fun _ => separate) environment Reference state allowAllocation

end

end Inversion.Runtime

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
