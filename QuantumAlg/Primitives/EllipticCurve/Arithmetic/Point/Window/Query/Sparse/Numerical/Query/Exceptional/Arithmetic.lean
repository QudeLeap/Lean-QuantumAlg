/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Source.Word

/-! # Exact full-frame setters for the real enable-and-negative-normal native query -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse.Source.Word

noncomputable section

open EncodedBit BinaryLabelEncoding

lemma exceptional_low_setter (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity)
    (ports : PortAssignment) (state : Frame.Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get state = false)
    (sourceCanonical : let grouped := (Placement.layout within ports).grouping state
      ((enable params within ports).get grouped.2 &&
      !(normal params within ports).get grouped.2) = true →
        Arithmetic.Sparse.Canonical params grouped.1.1.1.1)
    (targetCanonical : let grouped := (Placement.layout within ports).grouping state
      ((enable params within ports).get grouped.2 &&
      !(normal params within ports).get grouped.2) = true →
        Arithmetic.Sparse.Canonical params grouped.1.1.1.2) :
    let grouped := (Placement.layout within ports).grouping state
    exceptionalStep params within ports state =
      EncodedBit.WindowLookup.resultSetConstant (fieldTarget within ports)
        (if ((enable params within ports).get grouped.2 &&
      !(normal params within ports).get grouped.2) then
          Arithmetic.Sparse.ModularAddition.modularSumWord params
            grouped.1.1.1.1 grouped.1.1.1.2 else grouped.1.1.1.2) state := by
  let grouped := (Placement.layout within ports).grouping state
  let value := if ((enable params within ports).get grouped.2 &&
      !(normal params within ports).get grouped.2) then
    Arithmetic.Sparse.ModularAddition.modularSumWord params grouped.1.1.1.1 grouped.1.1.1.2
    else grouped.1.1.1.2
  have rebuilt := arithmeticState_reconstruct params within ports state clean
  have action : exceptionalStep params within ports state =
      arithmeticState params within ports grouped.1.1.1.1 value grouped.2.1 grouped.2.2 :=
    (congrArg (exceptionalStep params within ports) rebuilt).symm.trans
      (exceptional_label params within ports grouped.1.1.1.1 grouped.1.1.1.2
        grouped.2.1 grouped.2.2 sourceCanonical targetCanonical)
  have setting : EncodedBit.WindowLookup.resultSetConstant (fieldTarget within ports) value
      state = arithmeticState params within ports grouped.1.1.1.1 value
        grouped.2.1 grouped.2.2 := by
    refine (congrArg
      (EncodedBit.WindowLookup.resultSetConstant (fieldTarget within ports) value)
      rebuilt.symm).trans ?_
    apply (Placement.layout within ports).grouping.injective
    let initial := arithmeticState params within ports grouped.1.1.1.1 grouped.1.1.1.2
      grouped.2.1 grouped.2.2
    have located := congrArg (fun word : EncodedBit.Word (Frame.encoding capacity)
      (Arithmetic.Sparse.width params) => (Placement.layout within ports).grouping
        (EncodedBit.WindowLookup.resultSetConstant word value initial))
      (placed_groupedTarget within ports)
    have lifted := (Placement.layout within ports).grouping_resultSetConstant
      (groupedTarget within ports) value initial
    have initialGrouping := arithmeticState_grouping params within ports grouped.1.1.1.1
      grouped.1.1.1.2 grouped.2.1 grouped.2.2
    have nextGrouping := arithmeticState_grouping params within ports grouped.1.1.1.1
      value grouped.2.1 grouped.2.2
    exact located.symm.trans (lifted.trans
      ((congrArg (EncodedBit.WindowLookup.resultSetConstant (groupedTarget within ports) value)
        initialGrouping).trans
        ((groupedTarget_set within ports grouped.1.1.1.1 grouped.1.1.1.2 value grouped.2.1
          false false false grouped.2.2).trans nextGrouping.symm)))
  exact action.trans setting.symm

lemma exceptional_full_setter (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity)
    (ports : PortAssignment) (state : Frame.Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get state = false)
    (sourceCanonical : let grouped := (Placement.layout within ports).grouping state
      ((enable params within ports).get grouped.2 &&
      !(normal params within ports).get grouped.2) = true →
        Arithmetic.Sparse.Canonical params grouped.1.1.1.1)
    (targetCanonical : let grouped := (Placement.layout within ports).grouping state
      ((enable params within ports).get grouped.2 &&
      !(normal params within ports).get grouped.2) = true →
        Arithmetic.Sparse.Canonical params grouped.1.1.1.2) :
    exceptionalStep params within ports state =
      EncodedBit.WindowLookup.resultSetConstant (fullTarget capacity ports.target)
        (ports.target.value (exceptionalStep params within ports state)) state := by
  symm
  refine EncodedBit.WindowLookup.resultSetConstant_eq_of_readouts
    (Frame.encoding_surjective capacity) (fullTarget capacity ports.target)
    (WordPort.bit_index_injective capacity ports.target) _ state
    (exceptionalStep params within ports state) ?_ ?_
  · intro index
    exact WordPort.bit_get capacity ports.target index _
  · intro observed outside
    let grouped := (Placement.layout within ports).grouping state
    let value := if ((enable params within ports).get grouped.2 &&
      !(normal params within ports).get grouped.2) then
      Arithmetic.Sparse.ModularAddition.modularSumWord params grouped.1.1.1.1 grouped.1.1.1.2
      else grouped.1.1.1.2
    have actual : exceptionalStep params within ports state =
        EncodedBit.WindowLookup.resultSetConstant (fieldTarget within ports) value state :=
      exceptional_low_setter params within ports state clean sourceCanonical targetCanonical
    exact (congrArg observed.get actual).trans
      (EncodedBit.WindowLookup.resultSetConstant_observed (fieldTarget within ports) value
        observed (fun index => outside (Frame.Field.index within index)) state)

end
end Point.Window.Query.Sparse.Source.Word
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
