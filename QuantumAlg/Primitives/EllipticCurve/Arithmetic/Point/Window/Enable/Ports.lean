/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Selector
import all QuantumAlg.Components.Encoded.BitGates.Word.OneDirty.Layout

/-!
# Whole-digit enable on the actual parameterized window bank

The first two selector positions provide the original borrowed work and
output. Both exist even at capacity zero. The source consists of the actual
independent stream control and the requested address prefixIndex. Its width-one
case therefore uses the stream control alone. No payload or history bit is
assumed clean to obtain these positions.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Enable

noncomputable section

open QuantumAlg.EncodedBit

/-- The second actual selector work position receives the nonzero toggle. -/
def outputBit (capacity : Nat) : EncodedBit (encoding capacity) :=
  poolPrefixBit capacity ⟨1, by decide⟩

/-- The first actual selector work position is borrowed and restored. -/
def workBit (capacity : Nat) : EncodedBit (encoding capacity) :=
  poolPrefixBit capacity ⟨0, by decide⟩

lemma outputBit_clean (capacity : Nat) (state : Raw capacity)
    (clean : CleanSelectorPool state) : (outputBit capacity).get state = false :=
  poolPrefixBit_clean capacity _ state clean

private lemma pool_digit_ne (capacity : Nat) (prefixIndex : Fin 15) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (index : Fin (width + 1)) :
    (poolPrefixBit capacity prefixIndex).wire ≠
      (digitBit capacity stream width bounded index).wire := by
  refine Fin.cases ?_ (fun address => ?_) index
  · exact poolPrefixBit_stream_ne capacity prefixIndex stream
  · exact poolPrefixBit_address_ne capacity prefixIndex _

/-- Actual disjoint ports for the original one-dirty-bit whole-digit program. -/
def layout (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    Word.OneDirtyLayout (encoding := encoding capacity) (width + 1) where
  source := ⟨digitBit capacity stream width bounded⟩
  output := outputBit capacity
  work := workBit capacity
  source_injective := digitBit_injective capacity stream width bounded
  source_output_ne index := (pool_digit_ne capacity _ stream width bounded index).symm
  source_work_ne index := (pool_digit_ne capacity _ stream width bounded index).symm
  work_output_ne := by
    intro same
    have equal := poolPrefixBit_injective capacity same
    have positions := congrArg Fin.val equal
    contradiction

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Enable
