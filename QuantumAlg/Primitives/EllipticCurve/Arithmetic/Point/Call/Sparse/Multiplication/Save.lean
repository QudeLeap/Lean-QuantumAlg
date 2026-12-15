/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Value
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Value
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record
import all QuantumAlg.Components.Encoded.Circuit.Reference
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Reference

/-!
# The actual N-selected multiplication prefix on the original full bank

The actual multiplication prefix saves before executing the reused EEA.
Its selector is the original N wire. Complete-label equality for the save
is lifted over every original Window suffix and the same external Reference.
Neither the prefix program nor the mathematical product is a caller witness.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx) {services : ClassicalOracleModel}

/-- The literal second-call prefix executes its same complete selected-save label. -/
lemma sparse_multiplication_before_native_reference
    (environment : (Control.model services).Environment) (store : Store ctx)
    (state : Window.Raw capacity) {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor (physical.beforeOperator .multiplication environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (encodedReferenceVector (encoding := Window.encoding capacity) (QubitLayout.canonical _)
        physical.sameWires state reference) =
      encodedReferenceVector (encoding := Window.encoding capacity) (QubitLayout.canonical _)
        physical.sameWires
        (Save.Sparse.Selected.step params physical.within physical.odd
          (physical.selector .multiplication) (physical.selector_save_outside .multiplication)
          state.1, state.2) reference := by
  apply UnitaryCircuit.equalWires_reference_ket_of_eq ctx.quantumLayout physical.sameWires
    (physical.saveProgram .multiplication) environment.quantum
  apply UnitaryCircuit.Realizes.onBinaryPrefix_applyNormalized_encoded_ket_of_eq
    (Frame.encoding capacity) (.prod Window.addressEncoding (Window.extraEncoding capacity))
  exact (Save.Sparse.Selected.realizes params physical.within physical.odd
    (physical.selector .multiplication) (physical.selector_save_outside .multiplication)
    environment.quantum).apply_encoded_ket state.1

/-- The actual same prefix has the independent full product and retains all other real systems. -/
lemma sparse_multiplication_before_product_reference
    (environment : (Control.model services).Environment) (store : Store ctx)
    (state : Window.Raw capacity)
    (clean : Frame.work1 state.1 = 0) (flags : Save.Sparse.Selected.FlagsClean state.1)
    (selected : (physical.selector .multiplication).bit.get state.1 = true)
    (input numerator : Fin (2 ^ capacity))
    (sourceValue : (Save.Sparse.Selected.source params state.1).val = input.val)
    (multiplierValue : (Save.Sparse.Selected.multiplier params state.1).val = numerator.val)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor (physical.beforeOperator .multiplication environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (encodedReferenceVector (encoding := Window.encoding capacity) (QubitLayout.canonical _)
        physical.sameWires state reference) =
      encodedReferenceVector (encoding := Window.encoding capacity) (QubitLayout.canonical _)
        physical.sameWires
        (Inversion.Call.withSavedWord (product params physical.within input numerator) state.1,
          state.2) reference := by
  have actual := sparse_multiplication_before_native_reference physical environment store
    state reference
  have saved := sparse_multiplication_save_product_label params physical.within physical.odd
    (physical.selector .multiplication) (physical.selector_save_outside .multiplication)
    state.1 clean flags selected input numerator sourceValue multiplierValue inputBound
  exact actual.trans (congrArg (fun raw : Frame.Raw capacity =>
    encodedReferenceVector (encoding := Window.encoding capacity) (QubitLayout.canonical _)
      physical.sameWires (raw, state.2) reference) saved)

/-- False N saves the complete original Y, including every arbitrary noncanonical high bit. -/
lemma sparse_multiplication_before_inactive_reference
    (environment : (Control.model services).Environment) (store : Store ctx)
    (state : Window.Raw capacity)
    (clean : Frame.work1 state.1 = 0) (flags : Save.Sparse.Selected.FlagsClean state.1)
    (disabled : (physical.selector .multiplication).bit.get state.1 = false)
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor (physical.beforeOperator .multiplication environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (encodedReferenceVector (encoding := Window.encoding capacity) (QubitLayout.canonical _)
        physical.sameWires state reference) =
      encodedReferenceVector (encoding := Window.encoding capacity) (QubitLayout.canonical _)
        physical.sameWires
        (Inversion.Call.withSavedWord (Frame.numerator state.1) state.1, state.2) reference := by
  have actual := sparse_multiplication_before_native_reference physical environment store
    state reference
  have saved := Division.save_label_of_word params physical.within physical.odd
    (physical.selector .multiplication) (physical.selector_save_outside .multiplication)
    state.1 clean flags
    (by
      intro selected
      rw [disabled] at selected
      cases selected)
    (Frame.numerator state.1)
    (Save.Sparse.Selected.step_inactive_full params physical.within physical.odd
      (physical.selector .multiplication) (physical.selector_save_outside .multiplication)
      state.1 clean flags disabled)
  exact actual.trans (congrArg (fun raw : Frame.Raw capacity =>
    encodedReferenceVector (encoding := Window.encoding capacity) (QubitLayout.canonical _)
      physical.sameWires (raw, state.2) reference) saved)

end
end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
