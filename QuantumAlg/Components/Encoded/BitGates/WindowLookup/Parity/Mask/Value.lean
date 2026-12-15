/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.Word.ConstantXor
import all QuantumAlg.Core.Algorithm.ClassicalOp.Finite.Bits

/-! # Exact parity of the original selected measured-mask bits -/

namespace QuantumAlg.EncodedBit.WindowLookup.MaskParity

variable {wordWidth : Nat}

/-- Parity of the original mask positions selected by one actual static table word. -/
def maskValue (mask : CShape.Value (.bits wordWidth)) (constant : Fin (2 ^ wordWidth)) : Bool :=
  (Word.constantOneIndices constant).foldr
    (fun index tail => (mask.bitGet index).toBool ^^ tail) false

end QuantumAlg.EncodedBit.WindowLookup.MaskParity
