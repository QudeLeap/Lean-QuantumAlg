/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Controlled.Layout
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Controlled.Native
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Controlled.Runtime
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Controlled.Stored.Suffix
import all QuantumAlg.Core.Base.Accounting.Context.Embedding.Construction

/-! # The actual controlled arithmetic with fixed measured-result feedback -/

namespace QuantumAlg.MeasuredUncompute.InPlaceControlled

noncomputable section

open Execution MAU.Inversion.SharedEEA

/-- The same real finite cells select the fixed suffix and preserve the resident control. -/
def selectedSuffix (operation : InPlaceTarget.Operation) (modulus : Nat)
    (prime : Nat.Prime modulus) (allowAllocation : Bool := true) :
    Circuit (.quantum AlgorithmGate.model .empty) (context modulus.size) (context modulus.size)
      allowAllocation :=
  .embed (ContextEmbedding.identity (context modulus.size))
    (StoredSuffix.code operation modulus prime false)

/-- One native prefix, one actual unconditional reset, and one actual stored-result suffix. -/
def body (operation : InPlaceTarget.Operation) (modulus : Nat) (prime : Nat.Prime modulus)
    (allowAllocation : Bool := true) :
    Circuit (.quantum AlgorithmGate.model .empty) (context modulus.size) (context modulus.size)
      allowAllocation :=
  .seq (nativeCode modulus.size (beforeReset operation modulus prime) allowAllocation)
    (.seq (reset modulus.size allowAllocation) (selectedSuffix operation modulus prime
      allowAllocation))

/-- All three original stages retain exactly the full already allocated caller context. -/
lemma body_visited {allowAllocation : Bool} (operation : InPlaceTarget.Operation) (modulus : Nat)
    (prime : Nat.Prime modulus) (path : (body operation modulus prime allowAllocation).Path) :
    (body operation modulus prime allowAllocation).visitedContexts path =
      [context modulus.size, context modulus.size, context modulus.size] := rfl

end

end QuantumAlg.MeasuredUncompute.InPlaceControlled
