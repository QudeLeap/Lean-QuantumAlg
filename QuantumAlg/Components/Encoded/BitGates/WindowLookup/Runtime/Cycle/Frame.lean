/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Cycle.Frame
import all QuantumAlg.Core.Execution.Store
import Lean.Elab.Tactic.Omega

/-! # The existing runtime table references and their physical cycle parameters -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

open Execution

section

variable {width : Nat}

/-- Full untruncated table address, including the original most significant bit. -/
def index (top : Bool) (address : Fin (2 ^ width)) : Fin (2 ^ (width + 1)) :=
  ⟨address.val + if top then 2 ^ width else 0, by
    have bounded := address.isLt
    rw [pow_succ]
    cases top <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega⟩

end

section

variable {ctx : RuntimeCtx .quantum} {wordWidth lowWidth highRemaining : Nat}

/-- Every high/low feedback word is read from the same actual complete classical table array. -/
def splitInputs (source : CInputRef ctx
    (.fixedVector (2 ^ (highRemaining + lowWidth + 1)) (.unsignedWord wordWidth)))
    (top : Bool) (high : Fin (2 ^ highRemaining)) (low : Fin (2 ^ lowWidth)) :
    CInputRef ctx (.unsignedWord wordWidth) :=
  .vectorGet source (index top (joinedAddress high low))

end

variable {Data : Type} (encoding : BinaryLabelEncoding Data)

/-- Existing real systems and storage for one runtime load and paid measured unlookup. -/
structure CycleParameters (ctx : RuntimeCtx .quantum)
    (wordWidth lowWidth highRemaining : Nat) where
  frame : UnlookupFrame encoding wordWidth lowWidth highRemaining
  lookup : SelectorFrame encoding (highRemaining + lowWidth)
  outsideAddress : ∀ bit label, (frame.result.bit bit).wire ≠ (lookup.address label).wire
  outsideStack : ∀ bit label, (frame.result.bit bit).wire ≠ (lookup.stack label).wire
  physical : QubitLayout encoding.width
  sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires
  source : CInputRef ctx
    (.fixedVector (2 ^ (highRemaining + lowWidth + 1)) (.unsignedWord wordWidth))
  output : Fin wordWidth → CWriteRef ctx (.finite 2)
  mask : CWriteRef ctx (.bits wordWidth)
  parity : Fin (2 ^ lowWidth) → CWriteRef ctx .bit
  temporary : CWriteRef ctx .bit
  height : Nat
  covered : wordWidth ≤ 2 ^ height

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
