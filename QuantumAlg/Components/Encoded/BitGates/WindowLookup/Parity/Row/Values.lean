/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Parity.Mask.Value
import all QuantumAlg.Util.FinPow.BinaryBasis
import all QuantumAlg.Core.Algorithm.ClassicalOp

/-! # Original finite row inputs and mask constants -/

namespace QuantumAlg.EncodedBit.WindowLookup.MaskParity

variable {ctx : RuntimeCtx .quantum} {columns wordWidth : Nat}

/-- The actual parity cells, in the same original low-address index order. -/
def rowInput (parity : Fin columns → CWriteRef ctx .bit) :
    CInputRef ctx (.fixedVector columns .bit) :=
  .fixedVector fun index => .storage (parity index).toCStorageRef

/-- Decode only the branch's actual stored bit vector, least significant position first. -/
def storedConstant (value : CShape.Value (.fixedVector columns .bit)) : Fin (2 ^ columns) :=
  ⟨Nat.ofBits (fun index : Fin columns => (value.get index).toBool), Nat.ofBits_lt_two_pow _⟩

/-- The original measured mask determines the ideal value of the actually computed row vector. -/
def rowConstant (table : Fin columns → Fin (2 ^ wordWidth))
    (mask : CShape.Value (.bits wordWidth)) : Fin (2 ^ columns) :=
  ⟨Nat.ofBits (fun index => maskValue mask (table index)), Nat.ofBits_lt_two_pow _⟩

end QuantumAlg.EncodedBit.WindowLookup.MaskParity
