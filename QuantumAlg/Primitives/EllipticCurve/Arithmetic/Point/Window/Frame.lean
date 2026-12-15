/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Prefix

/-!
# Complete window bank with the actual selector-work deficit

Both coherent stream controls remain in the original point frame. Fifteen
address systems follow that frame. Additional real selector systems cover
only the deficit of the two original scan words; they are neither discarded
nor silently supplied by a cleanliness premise. This owner fixes coordinates
and retained unitary syntax. The enclosing allocation must pay for the whole
bank and establish its actual selector-work initialization. Backend-specific
arithmetic workspace remains a separately retained enclosing complement; this
module does not assert a complete arithmetic-backend space budget.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open BinaryLabelEncoding
open MAU.Inversion.SharedEEA

/-- Both complete original scan words are available before a table lookup. -/
def poolWordWidth (capacity : Nat) : Nat := 2 * (capacity.size + 1)

/-- Reserve only the missing positions of the fifteen-bit selector work bank. -/
def extraWidth (capacity : Nat) : Nat := 15 - poolWordWidth capacity

lemma selector_capacity (capacity : Nat) :
    15 ≤ poolWordWidth capacity + extraWidth capacity := by
  unfold extraWidth
  omega

/-- The same fifteen physical address systems are retained for every window. -/
abbrev Address := Fin (2 ^ 15)

/-- Every additional selector position is a real retained binary system. -/
abbrev Extra (capacity : Nat) := Fin (2 ^ extraWidth capacity)

/-- Original point frame, address word and explicitly charged selector deficit. -/
abbrev Raw (capacity : Nat) := Frame.Raw capacity × (Address × Extra capacity)

/-- Address order remains the original most-significant-bit-first order. -/
def addressEncoding : BinaryLabelEncoding Address := .finIdentity 15

/-- The extra positions remain observable even outside a clean caller boundary. -/
def extraEncoding (capacity : Nat) : BinaryLabelEncoding (Extra capacity) :=
  .finIdentity (extraWidth capacity)

/-- Full physical bank; no capacity promise deletes a retained subsystem. -/
@[implicit_reducible]
def encoding (capacity : Nat) : BinaryLabelEncoding (Raw capacity) :=
  .prod (Frame.encoding capacity) (.prod addressEncoding (extraEncoding capacity))

lemma encoding_width (capacity : Nat) :
    (encoding capacity).width =
      3 * capacity + 6 * capacity.size + 32 + extraWidth capacity := by
  change (Frame.encoding capacity).width + (15 + extraWidth capacity) = _
  rw [Frame.encoding_width]
  omega

lemma encoding_surjective (capacity : Nat) :
    Function.Surjective (encoding capacity).encode :=
  Scanned.product_total _ _ (Frame.encoding_surjective capacity)
    (Scanned.product_total _ _ (fun label => ⟨label, rfl⟩) (fun label => ⟨label, rfl⟩))

/-- Every original point wire precedes the two retained suffix words. -/
def pointBit (capacity : Nat) (bit : EncodedBit (Frame.encoding capacity)) :
    EncodedBit (encoding capacity) :=
  prodLeftBit (Frame.encoding capacity) (.prod addressEncoding (extraEncoding capacity)) bit

lemma pointBit_wire (capacity : Nat) (bit : EncodedBit (Frame.encoding capacity)) :
    (pointBit capacity bit).wire.val = bit.wire.val := rfl

lemma pointBit_get (capacity : Nat) (bit : EncodedBit (Frame.encoding capacity))
    (state : Raw capacity) : (pointBit capacity bit).get state = bit.get state.1 := rfl

/-- An address lens preserves its original position immediately after the point frame. -/
def addressBit (capacity : Nat) (index : Fin 15) : EncodedBit (encoding capacity) :=
  prodRightBit (Frame.encoding capacity) (.prod addressEncoding (extraEncoding capacity))
    (prodLeftBit addressEncoding (extraEncoding capacity) (finIdentityBit 15 index))

lemma addressBit_wire (capacity : Nat) (index : Fin 15) :
    (addressBit capacity index).wire.val = (Frame.encoding capacity).width + index.val := rfl

lemma addressBit_get (capacity : Nat) (index : Fin 15) (state : Raw capacity) :
    (addressBit capacity index).get state = state.2.1.val.testBit (14 - index.val) := rfl

/-- Every deficit position follows the entire original point and address bank. -/
def extraBit (capacity : Nat) (index : Fin (extraWidth capacity)) :
    EncodedBit (encoding capacity) :=
  prodRightBit (Frame.encoding capacity) (.prod addressEncoding (extraEncoding capacity))
    (prodRightBit addressEncoding (extraEncoding capacity)
      (finIdentityBit (extraWidth capacity) index))

lemma extraBit_wire (capacity : Nat) (index : Fin (extraWidth capacity)) :
    (extraBit capacity index).wire.val = (Frame.encoding capacity).width + 15 + index.val := by
  change (Frame.encoding capacity).width + (15 + index.val) = _
  omega

lemma extraBit_get (capacity : Nat) (index : Fin (extraWidth capacity)) (state : Raw capacity) :
    (extraBit capacity index).get state =
      state.2.2.val.testBit (extraWidth capacity - 1 - index.val) := rfl

lemma addressBit_injective (capacity : Nat) :
    Function.Injective (fun index => (addressBit capacity index).wire) := by
  intro left right same
  apply Fin.ext
  have positions := congrArg Fin.val same
  rw [addressBit_wire, addressBit_wire] at positions
  omega

lemma point_address_disjoint (capacity : Nat) (bit : EncodedBit (Frame.encoding capacity))
    (index : Fin 15) : (pointBit capacity bit).wire ≠ (addressBit capacity index).wire := by
  intro same
  have positions := congrArg Fin.val same
  rw [pointBit_wire, addressBit_wire] at positions
  have bounded := bit.wire.isLt
  omega

/-- Both existing stream controls retain their original point-frame positions. -/
def streamBit (capacity : Nat) (stream : Fin 2) : EncodedBit (encoding capacity) :=
  pointBit capacity
    (if stream.val = 0 then Frame.pointControlBit capacity else Frame.workBit capacity)

lemma streamBit_wire (capacity : Nat) (stream : Fin 2) :
    (streamBit capacity stream).wire.val =
      (Scanned.encoding capacity).width + capacity + (if stream.val = 0 then 0 else 2) := by
  unfold streamBit
  split_ifs
  · rw [pointBit_wire, Frame.pointControlBit_wire]
    omega
  · rw [pointBit_wire, Frame.workBit_wire]

/-- The actual original point body retains both suffix words without a gate or SWAP. -/
def suffixProgram {gates : GateModel} {oracles : OracleModel} (capacity : Nat)
    (body : UnitaryCircuit gates oracles
      (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum) :
    UnitaryCircuit gates oracles (QubitLayout.canonical (encoding capacity).width).toQuantum :=
  UnitaryCircuit.onBinaryPrefix (15 + extraWidth capacity) body

lemma suffixProgram_eventTrace {gates : GateModel} {oracles : OracleModel} (capacity : Nat)
    (body : UnitaryCircuit gates oracles
      (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum) :
    (suffixProgram capacity body).eventTrace = body.eventTrace :=
  UnitaryCircuit.unitaryCircuit_onBinaryPrefix_eventTrace (15 + extraWidth capacity) body

lemma suffixProgram_quantumTime {gates : GateModel} {oracles : OracleModel} (capacity : Nat)
    (body : UnitaryCircuit gates oracles
      (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum) :
    (suffixProgram capacity body).evaluatedEventDepth Resource.Event.quantumDuration =
      body.evaluatedEventDepth Resource.Event.quantumDuration :=
  UnitaryCircuit.unitaryCircuit_onBinaryPrefix_evaluatedEventDepth
    (15 + extraWidth capacity) _ body

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
