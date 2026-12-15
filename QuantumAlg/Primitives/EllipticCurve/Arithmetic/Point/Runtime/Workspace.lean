/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.RuntimeModulus.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Swap

/-!
# Explicit retained runtime workspace around the original point core

The logical modulus bound w, padded native width w+1, and physical point-frame
capacity are independent. No old point payload, high bit, tail or metadata is
assumed zero. This carrier declares the independent modulus, two fresh padding
bits, native flag/dirty work, multiplier dirty work and actual saved-word bank.
The later paid wrapper must allocate and charge these real systems once outside
multiple calls; this module alone does not claim that integration.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeWorkspace

noncomputable section

open BinaryLabelEncoding EncodedBit

open QuantumAlg.MAU.Multiplication.RuntimeModulus

/-- Padding for source/target, followed by the native reduction flag and dirty bit. -/
abbrev Flags := Bool × (Bool × (Bool × Bool))

def flagsEncoding : BinaryLabelEncoding Flags :=
  .prod .bool (.prod .bool (.prod .bool .bool))

/-- The modulus is a separate real word, never an implicit fourth point port. -/
abbrev Data (w : Nat) :=
  Word (w + 1) × (Flags ×
    (Word w × Bank.History (w + 1) w))

def encoding (w : Nat) : BinaryLabelEncoding (Data w) :=
  .prod (finIdentity (w + 1)) (.prod flagsEncoding
    (.prod (finIdentity w) (Bank.historyEncoding (w + 1) w)))

/-- Every declared physical workspace system is retained and counted. -/
def widthBudget (w : Nat) : Nat := w * (w + 1) + (w + 1) + w + 4

lemma encoding_width (w : Nat) : (encoding w).width = widthBudget w := by
  change (w + 1) + ((1 + (1 + (1 + 1))) +
    (w + (Bank.historyEncoding (w + 1) w).width)) = _
  rw [Bank.history_width]
  unfold widthBudget
  omega

/-- A mathematical zero label; actual paid preparation is a separate real instruction. -/
def zero (w : Nat) : Data w :=
  (0, ((false, (false, (false, false))), (0, Bank.zeroHistory (w + 1) w)))

/-- Loading the runtime modulus changes only its independently retained word. -/
def withModulus (w : Nat) (p : Word (w + 1)) : Data w := (p, (zero w).2)

lemma withModulus_read (w : Nat) (p : Word (w + 1)) :
    (withModulus w p).1 = p := rfl

lemma withModulus_work (w : Nat) (p : Word (w + 1)) :
    (withModulus w p).2 = (zero w).2 := rfl

/-- Core-first coordinates expose the complete original point frame plus paid workspace. -/
def coreFirstEncoding (w frameCapacity : Nat) :
    BinaryLabelEncoding (Frame.Raw frameCapacity × Data w) :=
  .prod (Frame.encoding frameCapacity) (encoding w)

/-- The actual prefix preparation convention keeps the whole original frame as its suffix. -/
def prefixEncoding (w frameCapacity : Nat) :
    BinaryLabelEncoding (Data w × Frame.Raw frameCapacity) :=
  .prod (encoding w) (Frame.encoding frameCapacity)

/-- This static role change emits no gate and gives no unallocated physical system. -/
def prefixView (w frameCapacity : Nat) :
    FullPlacement (coreFirstEncoding w frameCapacity) (prefixEncoding w frameCapacity) :=
  FullPlacement.prodSwap (Frame.encoding frameCapacity) (encoding w)

lemma prefixView_grouping (w frameCapacity : Nat) (workspace : Data w)
    (point : Frame.Raw frameCapacity) :
    (prefixView w frameCapacity).grouping (workspace, point) = (point, workspace) := rfl

lemma coreFirst_width (w frameCapacity : Nat) :
    (coreFirstEncoding w frameCapacity).width =
      (Frame.encoding frameCapacity).width + widthBudget w := by
  change (Frame.encoding frameCapacity).width + (encoding w).width = _
  rw [encoding_width]

lemma prefix_width (w frameCapacity : Nat) :
    (prefixEncoding w frameCapacity).width =
      widthBudget w + (Frame.encoding frameCapacity).width := by
  change (encoding w).width + (Frame.encoding frameCapacity).width = _
  rw [encoding_width]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeWorkspace
