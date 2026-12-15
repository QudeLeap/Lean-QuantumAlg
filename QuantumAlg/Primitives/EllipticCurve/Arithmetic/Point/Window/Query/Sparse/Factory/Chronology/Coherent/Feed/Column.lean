/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Selection

/-! # The selected feed moves the exact input digit and clears the consumed source coordinates -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable {ctx : RuntimeCtx .quantum} {totalBits active : Nat} {S Rest : Register}
  (ports : Ports ctx totalBits active)
  (partition : S.Index ≃ (Qubits active).Index × Rest.Index) (Reference : Register)

private lemma selected_feed_ket
    (input : (ctx.register.prod (S.prod Reference)).Index) :
    (selectedFeedOperator ports partition Reference).applyVec
        (NormalizedVector.ket input : HilbertVector (ctx.register.prod (S.prod Reference))) =
      (NormalizedVector.ket (selectedFeedBasis ports partition Reference input) :
        HilbertVector (ctx.register.prod (S.prod Reference))) :=
  UnitaryOperator.ofPerm_applyVec_ket (selectedFeedEquiv ports partition Reference) input

private lemma selected_feed_column_coordinates
    (input : (ctx.register.prod (S.prod Reference)).Index)
    (clear : (bankCoordinates ports.wires ports.qubits input.1).1 = Partner.zeroBits active) :
    let fed := selectedFeedBasis ports partition Reference input
    let physical := bankCoordinates ports.wires ports.qubits
    let source := partition input.2.1
    physical fed.1 = ((binaryEquiv active).symm source.1, (physical input.1).2) ∧
      partition fed.2.1 = (binaryEquiv active (Partner.zeroBits active), source.2) ∧
      fed.2.2 = input.2.2 := by
  intro fed physical source
  have onBank : physical fed.1 = ((binaryEquiv active).symm source.1,
      (physical input.1).2) := physical.apply_symm_apply _
  have onSource : partition fed.2.1 = (binaryEquiv active (physical input.1).1, source.2) :=
    partition.apply_symm_apply _
  exact ⟨onBank, onSource.trans (congrArg (fun digit =>
      (binaryEquiv active digit, source.2)) clear), rfl⟩

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
