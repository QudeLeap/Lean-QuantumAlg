/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

/-! # The static CNOT limit of one window lookup cycle -/

namespace QuantumAlg.EncodedBit.WindowLookup

/-- Independent quantum CNOT ceiling for the actual static load/unlookup pair. -/
public def staticCycleCnotLimit (wordWidth highRemaining lowWidth : Nat) : Nat :=
  (2 * (2 ^ (highRemaining + lowWidth) - 1) +
    2 * 2 ^ (highRemaining + lowWidth) * (2 * wordWidth - 1)) +
      (2 * (2 ^ lowWidth - 1) + (2 * 2 ^ (highRemaining + 1) * 2 ^ lowWidth - 2))

end QuantumAlg.EncodedBit.WindowLookup
