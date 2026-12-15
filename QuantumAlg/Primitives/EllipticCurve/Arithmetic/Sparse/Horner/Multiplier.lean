/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Readout

/-! # Complete parameterized words on original quantum multiplier ports -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner

noncomputable section

open QuantumAlg.EncodedBit

structure QuantumMultiplier (params : Parameters) {Saved : Type}
    (saved : BinaryLabelEncoding Saved) where
  ports : Fin (width params) → MultiplierPort params saved
  value : Word params → Saved → Word params
  reads : ∀ source retained index,
    operandMultiplierValue params saved (ports index) source retained =
      (value source retained).val.testBit index.val

namespace QuantumMultiplier

variable (params : Parameters) {Saved : Type} (saved : BinaryLabelEncoding Saved)

/-- The restored original addend remains a valid quantum multiplier, including for squaring. -/
def source : QuantumMultiplier params saved where
  ports := MultiplierPort.addend
  value := fun word _ => word
  reads := fun _ _ _ => rfl

def retained (word : Saved → Word params) (bits : Fin (width params) → EncodedBit saved)
    (reads : ∀ state index, (bits index).get state = (word state).val.testBit index.val) :
    QuantumMultiplier params saved where
  ports := fun index => .retained (bits index)
  value := fun _ => word
  reads := fun _ state index => reads state index

end QuantumMultiplier

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner
