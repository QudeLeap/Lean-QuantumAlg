/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Decoded
import all QuantumAlg.Core.Execution.Measurement.Sequence

/-! # The fixed measured program on the same borrowed message and supplied Bell pairs -/

namespace QuantumAlg.SuperdenseCoding.Execution

noncomputable section

open QuantumAlg.Execution

private def nativeReadouts (count : Nat) :
    Circuit controlledModel (context count) (context count) false :=
  Circuit.measurementSequence (readouts count)

/-- The real classical controls, fixed decoder, and original measured outputs. -/
private def nativeCode (count : Nat) :
    Circuit controlledModel (context count) (context count) false :=
  (decodeStoredMessage count).seq (nativeReadouts count)

end

end QuantumAlg.SuperdenseCoding.Execution
