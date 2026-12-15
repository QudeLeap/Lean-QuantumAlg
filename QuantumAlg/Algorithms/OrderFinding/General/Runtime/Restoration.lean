/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Construction
import all QuantumAlg.Core.Execution.Circuit.Restoration

/-!
# Joint restoration of actual modulus, base and external reference

The input frame has no borrowed quantum wire, and both original classical
words have the protected borrowed-input role. The actual source preparation,
measurement and runtime recovery therefore restore the complete borrowed
observation jointly with an arbitrary external reference, for every state.
-/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint

open Execution

noncomputable section

private lemma noBorrowedQuantum (width : Nat) : (pre width).borrowedQuantumWires = [] := by
  have subset := (pre width).borrowedQuantumWires_sublist
  rw [pre_quantumWires width] at subset
  exact List.sublist_nil.mp subset

/-- Sampling and runtime recovery preserve all borrowed input/reference correlations jointly. -/
lemma code_borrowedRestored (t width : Nat)
    (environment : (Sampling.Native.Framed.model t width).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (pre width) Reference
      ((Sampling.Native.Framed.model t width).HiddenState × History)) :
    (code t width).BorrowedRestored Reference state
      ((code t width).execute environment Reference state) :=
  Circuit.borrowedRestored_of_noBorrowedQuantum (code t width) environment
    (noBorrowedQuantum width) Reference state

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint
