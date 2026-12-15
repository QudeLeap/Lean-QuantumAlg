/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Frame

/-! # The original borrowed words of a runtime lookup table -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width wordWidth : Nat}

/-- Decode only the nominal unsigned-word representation read by the actual branch. -/
def wordEncoding : CShape.Value (.unsignedWord wordWidth) → Fin (2 ^ wordWidth)
  | .unsignedWord value => value

/-- The fixed template's literal words are selected by the array value actually read at runtime. -/
def tableValue (stored : CShape.Value (.fixedVector (2 ^ (width + 1))
    (.unsignedWord wordWidth))) (top : Bool) (address : Fin (2 ^ width)) :
    Fin (2 ^ wordWidth) := wordEncoding (stored.get (index top address))

/-- Each template row is exactly a structural read from the same real array. -/
lemma tableValue_read (source : CInputRef ctx
    (.fixedVector (2 ^ (width + 1)) (.unsignedWord wordWidth))) (store : Store ctx)
    (top : Bool) (address : Fin (2 ^ width)) :
    tableValue (store.read source) top address =
      wordEncoding (store.read (.vectorGet source (index top address))) := rfl

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
