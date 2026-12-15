/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber
import all QuantumAlg.Components.Encoded.BitGates.BinaryLabelEncoding

/-!
# Complete right-component word labels in a product encoding

Original word bits act only on their original component. Finite XOR and
the mathematical word setter therefore keep the entire other component,
with both register widths and all values left abstract.
-/

namespace QuantumAlg.EncodedBit.Word

noncomputable section

variable {Data Extra : Type} {encoding : BinaryLabelEncoding Data}
    (extra : BinaryLabelEncoding Extra) {width : Nat}

/-- The original word occupies the same right component of the complete product. -/
def onProductRight (word : Word encoding width) :
    Word (BinaryLabelEncoding.prod extra encoding) width :=
  ⟨fun index => BinaryLabelEncoding.prodRightBit extra encoding (word.bit index)⟩

/-- Every original finite XOR leaves the complete other component unchanged. -/
lemma xorConstantStep_onProductRight (word : Word encoding width) (constant : Fin (2 ^ width))
    (state : Data) (other : Extra) :
    xorConstantStep (onProductRight extra word) constant (other, state) =
      (other, xorConstantStep word constant state) := by
  rw [xorConstantStep_eq_indicesStep, xorConstantStep_eq_indicesStep]
  have fold (indices : List (Fin width)) (state : Data) :
      xorConstantIndicesStep (onProductRight extra word) indices (other, state) =
        (other, xorConstantIndicesStep word indices state) := by
    induction indices generalizing state with
    | nil => rfl
    | cons index rest ih =>
        change xorConstantIndicesStep (onProductRight extra word) rest
            (other, (word.bit index).flip state) =
          (other, xorConstantIndicesStep word rest ((word.bit index).flip state))
        exact ih _
  exact fold _ state

/-- The same full-label setter keeps every original coordinate in the other component. -/
lemma resultSetConstant_onProductRight (word : Word encoding width) (value : Fin (2 ^ width))
    (state : Data) (other : Extra) :
    WindowLookup.resultSetConstant (onProductRight extra word) value (other, state) =
      (other, WindowLookup.resultSetConstant word value state) := by
  unfold WindowLookup.resultSetConstant
  exact xorConstantStep_onProductRight extra word _ state other

end

end QuantumAlg.EncodedBit.Word
