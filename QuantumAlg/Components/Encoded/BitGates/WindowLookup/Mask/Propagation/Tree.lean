/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask

/-! # Representatives of fixed-width intervals in a selected target mask -/

namespace QuantumAlg.EncodedBit.WindowLookup

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- The fixed interval tree has one optional active wire at each physical or padded leaf. -/
inductive MaskTree (encoding : BinaryLabelEncoding Data) : Nat → Type
  | leaf (bit : Option (EncodedBit encoding)) : MaskTree encoding 0
  | fork {height : Nat} (left right : MaskTree encoding height) : MaskTree encoding (height + 1)

namespace MaskTree

/-- The original, ordered active bits in the fixed interval. -/
def activeBits : {height : Nat} → MaskTree encoding height → List (EncodedBit encoding)
  | _, .leaf bit => bit.toList
  | _, .fork left right => left.activeBits ++ right.activeBits

/-- The representative is the first active wire in the original interval. -/
def representative : {height : Nat} → MaskTree encoding height → Option (EncodedBit encoding)
  | _, .leaf bit => bit
  | _, .fork left right =>
    match left.representative with
    | none => right.representative
    | some bit => some bit

/-- Splitting a populated left child only adds a representative from its right sibling. -/
def addedRepresentative {height : Nat} (left right : MaskTree encoding height) :
    Option (EncodedBit encoding) :=
  match left.representative with
  | none => none
  | some _ => right.representative

/-- Each representative is a physical active wire of the interval it represents. -/
lemma representative_mem {height : Nat} (tree : MaskTree encoding height)
    {bit : EncodedBit encoding} (selected : tree.representative = some bit) :
    bit ∈ tree.activeBits := by
  induction tree with
  | leaf entry =>
      cases entry with
      | none => simp only [representative, reduceCtorEq] at selected
      | some candidate => simpa only [activeBits, Option.toList, List.mem_singleton]
          using (Option.some.inj selected).symm
  | fork left right leftMem rightMem =>
      cases retained : left.representative with
      | none =>
          exact List.mem_append_right _ (rightMem
            (by simpa only [representative, retained] using selected))
      | some candidate =>
          exact List.mem_append_left _ (leftMem
            (by simpa only [representative, retained] using selected))

/-- A split retains the parent and contributes exactly one extra target when both children exist. -/
lemma representative_split {height : Nat} (left right : MaskTree encoding height) :
    ((addedRepresentative left right).toList ++ (representative (.fork left right)).toList).Perm
      (left.representative.toList ++ right.representative.toList) := by
  cases first : left.representative with
  | none => simp [addedRepresentative, representative, first, Option.toList]
  | some firstBit =>
      cases second : right.representative with
      | none => simp [addedRepresentative, representative, first, second, Option.toList]
      | some secondBit =>
          simpa [addedRepresentative, representative, first, second, Option.toList]
            using (List.Perm.swap firstBit secondBit [])

end MaskTree

end

end QuantumAlg.EncodedBit.WindowLookup
