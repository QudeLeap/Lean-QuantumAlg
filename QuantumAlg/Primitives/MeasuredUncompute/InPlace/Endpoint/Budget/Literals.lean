/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Endpoint.Budget.Syntax
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Preparation.LiteralSeed
import all QuantumAlg.Components.Encoded.BitGates.Word.BasisLoad

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Native.ForwardBudgetSyntax
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Native.Budget
import all QuantumAlg.Primitives.MAU.Multiplication.VariableGidney.Resources
import all QuantumAlg.Primitives.MeasuredUncompute.Native.Product.Selection
import all QuantumAlg.Components.Encoded.BitGates.Resources
import all QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Util.Entrypoint.Literal.Nat

/-! # Native pool sizes shared by measured in-place multiplication and division -/

namespace QuantumAlg.MeasuredUncompute

lemma literal_inPlaceSeedCount (modulus : Nat) :
    EncodedBit.Word.BasisLoad.xCount (InPlacePreparation.loadConstant modulus) =
      measuredInPlaceSeedCount% modulus := by
  exact InPlacePreparation.seedXCount_eq_actual modulus

open MAU.Inversion.SharedEEA

/-- The native inversion pass uses all three gate coordinates of its fixed alphabet. -/
lemma literal_inPlaceNative_card (width : Nat) :
    (NativeBudget.inPlace width).card = 3 * (literalNatLeft% literal_inPlaceBound, width) := by
  rw [literal_inPlaceBound]
  simp [NativeBudget.inPlace, MAU.Addition.Gidney.offsetAlphabet,
    EncodedBit.GateSpec.primitiveAlphabet, Multiset.card_nsmul, ResourcePool.ofList, Nat.mul_comm]

/-- Each addressed product stage uses the same three native gate coordinates. -/
lemma literal_productNative_card (width : Nat) :
    (MAU.Multiplication.VariableGidney.nativeBudget width).card =
      3 * (width * (literalNatLeft% literal_stageBound, width)) := by
  rw [literal_stageBound]
  simp [MAU.Multiplication.VariableGidney.nativeBudget,
    MAU.Multiplication.VariableGidney.stageBudget, EncodedBit.GateSpec.primitiveAlphabet,
    Multiset.card_nsmul, ResourcePool.ofList, Nat.mul_left_comm, Nat.mul_comm]

/-- The two product passes surround one correction per physical bit. -/
lemma literal_correctionNative_card (width : Nat) :
    (NativeProductCorrection.nativeBudget width).card =
      3 * (width * (literalNatLeft% literal_stageBound, width)) +
        (width + 3 * (width * (literalNatLeft% literal_stageBound, width))) := by
  rw [NativeProductCorrection.nativeBudget, Multiset.card_add, Multiset.card_add,
    literal_productNative_card]
  simp [ResourcePool.singleton, Multiset.card_nsmul]

end QuantumAlg.MeasuredUncompute
