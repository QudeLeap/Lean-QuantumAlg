/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Digit

/-! # The updated point leaves the actual selected digit on its original wires -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open EncodedBit

noncomputable section

private lemma digit_get_of_same_flags_address
    (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (bit : Fin (width + 1)) (first last : Raw capacity)
    (flags : first.1.2 = last.1.2) (address : first.2.1 = last.2.1) :
    (digitBit capacity stream width bounded bit).get first =
      (digitBit capacity stream width bounded bit).get last := by
  refine Fin.cases ?_ ?_ bit
  · change (streamBit capacity stream).get first = (streamBit capacity stream).get last
    unfold streamBit
    split
    · simp only [pointBit_get, Frame.pointControlBit_get]
      exact congrArg (fun controls : Frame.Controls => controls.1) flags
    · simp only [pointBit_get, Frame.workBit_get]
      exact congrArg (fun controls : Frame.Controls => controls.2.2) flags
  · intro position
    let stored : Fin 15 := ⟨position.val, position.isLt.trans_le bounded⟩
    change (addressBit capacity stored).get first = (addressBit capacity stored).get last
    rw [addressBit_get, addressBit_get, address]


end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
