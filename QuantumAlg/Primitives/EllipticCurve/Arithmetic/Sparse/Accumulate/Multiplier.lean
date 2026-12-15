/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Multiplier

/-! # Retained multiplier words for source-restoring sparse accumulation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate

noncomputable section

open QuantumAlg.EncodedBit

/-- The multiplier is retained independently of the source word that is doubled. -/
structure RetainedMultiplier (params : Parameters) {Saved : Type}
    (saved : BinaryLabelEncoding Saved) where
  /-- Read the complete multiplier from the retained coordinates. -/
  value : Saved → Word params
  /-- The actual original bit used by each low-to-high addition stage. -/
  bits : Fin (width params) → EncodedBit saved
  /-- Each selected physical bit reads the corresponding multiplier digit. -/
  reads : ∀ retained index, (bits index).get retained = (value retained).val.testBit index.val

namespace RetainedMultiplier

variable {params : Parameters} {Saved : Type} {saved : BinaryLabelEncoding Saved}

/-- Use the same retained physical ports in the existing selected-add interface. -/
def quantum (multiplier : RetainedMultiplier params saved) :
    Horner.QuantumMultiplier params saved :=
  Horner.QuantumMultiplier.retained params saved multiplier.value multiplier.bits multiplier.reads

end RetainedMultiplier

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate
