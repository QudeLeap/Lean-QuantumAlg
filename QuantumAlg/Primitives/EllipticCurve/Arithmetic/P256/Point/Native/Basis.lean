/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.FullPlacement
import all QuantumAlg.Components.Encoded.BitGates.Realization
import all QuantumAlg.Core.Base.Tensor.Certified
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.Point.Frame

/-! # Point frame, borrowed flag and reference action shared by native placements -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Native

noncomputable section

open QuantumAlg.EncodedBit
open scoped BigOperators

abbrev Circuit := UnitaryCircuit AlgorithmGate.model .empty
  (QubitLayout.canonical Frame.encoding.width).toQuantum

def ket (state : Frame.Raw) :
    NormalizedVector (QubitLayout.canonical Frame.encoding.width).toQuantum.register :=
  NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm (Frame.encoding.encode state))

namespace BorrowedControl

/-- The original second scan-address system, physically distinct from the arithmetic flags. -/
def flag : EncodedBit Frame.encoding :=
  Frame.scanBit (MAU.Inversion.SharedEEA.Scanned.addressBit 256 ⟨1, by decide⟩)

lemma flag_wire : flag.wire.val = 560 := by
  rw [flag, Frame.scanBit_wire, MAU.Inversion.SharedEEA.Scanned.addressBit_wire]
  rw [MAU.Inversion.SharedEEA.encoding_width]
  decide

end BorrowedControl

private lemma placed_count {Source Target : Type}
    {source : BinaryLabelEncoding Source} {target : BinaryLabelEncoding Target}
    (layout : FullPlacement source target)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical source.width).toQuantum)
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty)) (amount : Nat)
    (law : ResourcePool.count focus body.eventCost = amount) :
    ResourcePool.count focus (layout.place body).eventCost = amount := by
  have ledger : (layout.place body).eventCost = body.eventCost :=
    UnitaryCircuit.placeAt_eventCost _ _ _ _ body
  exact (congrArg (ResourcePool.count (model := .quantum AlgorithmGate.model .empty) focus)
    ledger).trans law

private lemma reference_ket_of_actual {count : Nat} {layout : QuantumLayout count}
    (body : UnitaryCircuit AlgorithmGate.model .empty layout)
    (environment : OracleModel.empty.Interpretation) (initial final : layout.register.Index)
    (actual : body.applyNormalized environment (NormalizedVector.ket initial) =
      NormalizedVector.ket final) {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor (body.matrix environment) (1 : UnitaryOperator Reference) :
        HilbertOperator (layout.register.prod Reference))
        (NormalizedVector.ket (R := layout.register.prod Reference) (initial, reference)).vec =
      (NormalizedVector.ket (R := layout.register.prod Reference) (final, reference)).vec := by
  have pure := congrArg NormalizedVector.vec actual
  change (body.matrix environment).applyVec (NormalizedVector.ket initial).vec =
    (NormalizedVector.ket final).vec at pure
  change (UnitaryOperator.prodTensor (body.matrix environment)
    (1 : UnitaryOperator Reference)).applyVec _ = _
  rw [← HilbertVector.prodTensor_ket, UnitaryOperator.prodTensor_applyVec_prodTensor,
    pure, UnitaryOperator.one_applyVec, HilbertVector.prodTensor_ket]

private lemma reference_sum_of_actual {count : Nat} {layout : QuantumLayout count}
    (body : UnitaryCircuit AlgorithmGate.model .empty layout)
    (environment : OracleModel.empty.Interpretation) {Index : Type} [Fintype Index]
    (initial final : Index → layout.register.Index)
    (actual : ∀ index, body.applyNormalized environment (NormalizedVector.ket (initial index)) =
      NormalizedVector.ket (final index)) {Reference : Register}
    (reference : Index → Reference.Index) (amplitude : Index → ℂ) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor (body.matrix environment) (1 : UnitaryOperator Reference) :
        HilbertOperator (layout.register.prod Reference))
        (∑ index, amplitude index • (NormalizedVector.ket
          (R := layout.register.prod Reference) (initial index, reference index)).vec) =
      ∑ index, amplitude index • (NormalizedVector.ket
        (R := layout.register.prod Reference) (final index, reference index)).vec := by
  rw [HilbertOperator.applyVec_sum]
  apply Finset.sum_congr rfl
  intro index _
  rw [HilbertOperator.applyVec_smul]
  exact congrArg (fun value => amplitude index • value)
    (reference_ket_of_actual body environment _ _ (actual index) (reference index))

def referenceOperator (body : Circuit) (environment : OracleModel.empty.Interpretation)
    (Reference : Register) : HilbertOperator
    ((QubitLayout.canonical Frame.encoding.width).toQuantum.register.prod Reference) :=
  UnitaryOperator.prodTensor (body.matrix environment) (1 : UnitaryOperator Reference)

def referenceVector {Reference : Register} {Index : Type} [Fintype Index]
    (states : Index → Frame.Raw) (reference : Index → Reference.Index)
    (amplitude : Index → ℂ) : HilbertVector
    ((QubitLayout.canonical Frame.encoding.width).toQuantum.register.prod Reference) :=
  ∑ index, amplitude index • (NormalizedVector.ket
    (R := (QubitLayout.canonical Frame.encoding.width).toQuantum.register.prod Reference)
    ((QubitLayout.canonical _).basisEquiv.symm (Frame.encoding.encode (states index)),
      reference index)).vec

/-- Extend the same actual complete physical circuit, without adding an algorithm wire. -/
lemma coherent_of_basis (body : Circuit) (environment : OracleModel.empty.Interpretation)
    {Reference : Register} {Index : Type} [Fintype Index] (initial final : Index → Frame.Raw)
    (actual : ∀ index, body.applyNormalized environment (ket (initial index)) = ket (final index))
    (reference : Index → Reference.Index) (amplitude : Index → ℂ) :
    HilbertOperator.applyVec (referenceOperator body environment Reference)
        (referenceVector initial reference amplitude) = referenceVector final reference amplitude :=
  reference_sum_of_actual body environment _ _ actual reference amplitude

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Native
