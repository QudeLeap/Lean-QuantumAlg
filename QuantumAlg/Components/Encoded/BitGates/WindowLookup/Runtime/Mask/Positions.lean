/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Parallel
import all QuantumAlg.Components.Encoded.BitGates.BinaryLabelEncoding
import all QuantumAlg.Core.Base.Layout.Qubit

/-! # Use the original local physical qubit identities for a separated interval -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

noncomputable section

private def physicalLayout (ctx : RuntimeCtx .quantum) : QubitLayout ctx.systemCount where
  physical_idx := fun index => (ctx.quantumLayout.wire index).identity
  physical_idx_injective := ctx.quantumLayout.identityInjective

private lemma physical_wires (ctx : RuntimeCtx .quantum)
    (qubits : ∀ index, (ctx.quantumLayout.wire index).dimension = 2) :
    (physicalLayout ctx).toQuantum.wires = ctx.quantumLayout.wires := by
  unfold QuantumLayout.wires
  apply congrArg List.ofFn
  funext index
  rw [QubitLayout.toQuantum_wire]
  exact QuantumWire.ext rfl (qubits index).symm

/-- No physical identity or order is altered when the two local scopes are selected. -/
def Interval.ofPositions {ctx : RuntimeCtx .quantum} {leftWidth rightWidth : Nat}
    (qubits : ∀ index, (ctx.quantumLayout.wire index).dimension = 2)
    (left : Fin leftWidth → Fin ctx.systemCount) (right : Fin rightWidth → Fin ctx.systemCount)
    (separate : ∀ a b, left a ≠ right b)
    (first : Fin leftWidth → CInputRef ctx .bit) (second : Fin rightWidth → CInputRef ctx .bit) :
    Interval ctx where
  Data := Fin (2 ^ ctx.systemCount)
  encoding := BinaryLabelEncoding.finIdentity ctx.systemCount
  physical := physicalLayout ctx
  sameWires := physical_wires ctx qubits
  leftWidth := leftWidth
  rightWidth := rightWidth
  left := fun index => BinaryLabelEncoding.finIdentityBit ctx.systemCount (left index)
  right := fun index => BinaryLabelEncoding.finIdentityBit ctx.systemCount (right index)
  apart := separate
  first := first
  second := second

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
