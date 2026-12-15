/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Swap
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Compose

/-!
# Two coherent stream roles on the same complete capacity bank

Only the static source roles of C and W are exchanged for the second
stream. Their physical identities, N, all original point data and the
fifteen address systems and every actual selector-deficit system remain
in the same bank. A program is actually
placed through this certificate; no runtime swap is executed. The other
coherent stream bit supplies the original body W, with arbitrary value.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open QuantumAlg.EncodedBit

private def identityPlacement {Data : Type} (encoding : BinaryLabelEncoding Data) :
    FullPlacement encoding encoding :=
  FullPlacement.ofGrouping encoding encoding (Equiv.refl _) (Equiv.refl _)
    (fun _ _ => rfl)

private lemma identityPlacement_wire {Data : Type} (encoding : BinaryLabelEncoding Data)
    (index : Fin encoding.width) : (identityPlacement encoding).mappedWire index = index := by
  apply Fin.ext
  change FullPlacement.wireAddress encoding encoding (Equiv.refl _) index.val = index.val
  exact dite_eq_left index.isLt

private def prependPlacement {Prefix Source Target : Type}
    (prefixEncoding : BinaryLabelEncoding Prefix) {source : BinaryLabelEncoding Source}
    {target : BinaryLabelEncoding Target} (whole : FullPlacement source target) :
    FullPlacement (.prod prefixEncoding source) (.prod prefixEncoding target) :=
  (FullPlacement.prodSwap prefixEncoding source).compose
    ((whole.appendRight prefixEncoding).compose (FullPlacement.prodSwap target prefixEncoding))

private lemma prependPlacement_grouping {Prefix Source Target : Type}
    (prefixEncoding : BinaryLabelEncoding Prefix) {source : BinaryLabelEncoding Source}
    {target : BinaryLabelEncoding Target} (whole : FullPlacement source target)
    (state : Prefix × Target) :
    (prependPlacement prefixEncoding whole).grouping state =
      (state.1, whole.grouping state.2) := rfl

private lemma prependPlacement_left {Prefix Source Target : Type}
    (prefixEncoding : BinaryLabelEncoding Prefix) {source : BinaryLabelEncoding Source}
    {target : BinaryLabelEncoding Target} (whole : FullPlacement source target)
    (index : Fin prefixEncoding.width) :
    (prependPlacement prefixEncoding whole).mappedWire
        (Fin.castAdd source.width index) =
      Fin.castAdd target.width index := by
  simp only [prependPlacement, FullPlacement.compose_mappedWire,
    FullPlacement.prodSwap_mappedWire_left, FullPlacement.appendRight_mappedWire_extra,
    FullPlacement.prodSwap_mappedWire_right]

private lemma prependPlacement_right {Prefix Source Target : Type}
    (prefixEncoding : BinaryLabelEncoding Prefix) {source : BinaryLabelEncoding Source}
    {target : BinaryLabelEncoding Target} (whole : FullPlacement source target)
    (index : Fin source.width) :
    (prependPlacement prefixEncoding whole).mappedWire
        (Fin.natAdd prefixEncoding.width index) =
      Fin.natAdd prefixEncoding.width (whole.mappedWire index) := by
  simp only [prependPlacement, FullPlacement.compose_mappedWire,
    FullPlacement.prodSwap_mappedWire_right, FullPlacement.appendRight_mappedWire_source,
    FullPlacement.prodSwap_mappedWire_left]

private def controlSwap : Frame.Controls ≃ Frame.Controls where
  toFun value := (value.2.2, (value.2.1, value.1))
  invFun value := (value.2.2, (value.2.1, value.1))
  left_inv _ := rfl
  right_inv _ := rfl

private def controlPlacement : FullPlacement Frame.controlsEncoding Frame.controlsEncoding :=
  FullPlacement.ofGrouping _ _ controlSwap (Equiv.swap (0 : Fin 3) (2 : Fin 3)) (by
    rintro ⟨first, normal, second⟩ index
    fin_cases index <;> cases first <;> cases normal <;> cases second <;> rfl)

private lemma controlPlacement_wire (index : Fin 3) :
    controlPlacement.mappedWire index = Equiv.swap (0 : Fin 3) 2 index := by
  apply Fin.ext
  change FullPlacement.wireAddress Frame.controlsEncoding Frame.controlsEncoding
    (Equiv.swap (0 : Fin 3) (2 : Fin 3)) index.val = _
  exact dite_eq_left index.isLt

private def pointSwap (capacity : Nat) :
    FullPlacement (Frame.encoding capacity) (Frame.encoding capacity) :=
  prependPlacement (MAU.Inversion.SharedEEA.Scanned.OutputCopy.encoding capacity) controlPlacement

private lemma pointSwap_grouping (capacity : Nat) (state : Frame.Raw capacity) :
    (pointSwap capacity).grouping state =
      (state.1, (state.2.2.2, (state.2.2.1, state.2.1))) :=
  prependPlacement_grouping _ _ state

/-- Public stream selection changes only the static C/W roles on the complete existing bank. -/
def streamPlacement (capacity : Nat) (stream : Fin 2) :
    FullPlacement (encoding capacity) (encoding capacity) :=
  if stream.val = 0 then identityPlacement (encoding capacity)
  else (pointSwap capacity).appendRight (.prod addressEncoding (extraEncoding capacity))

lemma streamPlacement_grouping (capacity : Nat) (stream : Fin 2) (state : Raw capacity) :
    (streamPlacement capacity stream).grouping state =
      if stream.val = 0 then state
      else ((state.1.1, (state.1.2.2.2, (state.1.2.2.1, state.1.2.1))), state.2) := by
  by_cases first : stream.val = 0
  · rw [streamPlacement, ite_eq_left first, ite_eq_left first]
    rfl
  · rw [streamPlacement, ite_eq_right first, ite_eq_right first]
    exact congrArg (fun point => (point, state.2)) (pointSwap_grouping capacity state.1)

lemma streamPlacement_address (capacity : Nat) (stream : Fin 2) (index : Fin 15) :
    (streamPlacement capacity stream).mappedWire (addressBit capacity index).wire =
      (addressBit capacity index).wire := by
  by_cases first : stream.val = 0
  · rw [streamPlacement, ite_eq_left first]
    exact identityPlacement_wire _ _
  · rw [streamPlacement, ite_eq_right first]
    exact FullPlacement.appendRight_mappedWire_extra (pointSwap capacity)
      (.prod addressEncoding (extraEncoding capacity)) (Fin.castAdd (extraWidth capacity) index)

/-- Every paid selector-deficit system is retained at its actual original position. -/
lemma streamPlacement_extra (capacity : Nat) (stream : Fin 2) (index : Fin (extraWidth capacity)) :
    (streamPlacement capacity stream).mappedWire (extraBit capacity index).wire =
      (extraBit capacity index).wire := by
  by_cases first : stream.val = 0
  · rw [streamPlacement, ite_eq_left first]
    exact identityPlacement_wire _ _
  · rw [streamPlacement, ite_eq_right first]
    exact FullPlacement.appendRight_mappedWire_extra (pointSwap capacity)
      (.prod addressEncoding (extraEncoding capacity)) (Fin.natAdd 15 index)

/-- Stream selection preserves every address and selector-deficit wire. -/
lemma streamPlacement_suffix (capacity : Nat) (stream : Fin 2)
    (index : Fin (15 + extraWidth capacity)) :
    (streamPlacement capacity stream).mappedWire
        (Fin.natAdd (Frame.encoding capacity).width index) =
      Fin.natAdd (Frame.encoding capacity).width index := by
  by_cases first : stream.val = 0
  · rw [streamPlacement, ite_eq_left first]
    exact identityPlacement_wire _ _
  · rw [streamPlacement, ite_eq_right first]
    exact FullPlacement.appendRight_mappedWire_extra (pointSwap capacity)
      (.prod addressEncoding (extraEncoding capacity)) index

/-- Stream selection preserves the independent N label. -/
lemma streamPlacement_normal (capacity : Nat) (stream : Fin 2) (state : Raw capacity) :
    ((streamPlacement capacity stream).grouping state).1.2.2.1 = state.1.2.2.1 := by
  rw [streamPlacement_grouping]
  split_ifs <;> rfl

/-- Place the complete point body beside both suffix words through the actual static stream map. -/
def program {gates : GateModel} {oracles : OracleModel} (capacity : Nat) (stream : Fin 2)
    (body : UnitaryCircuit gates oracles
      (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum) :
    UnitaryCircuit gates oracles (QubitLayout.canonical (encoding capacity).width).toQuantum :=
  (streamPlacement capacity stream).place (suffixProgram capacity body)

lemma program_eventTrace {gates : GateModel} {oracles : OracleModel} (capacity : Nat)
    (stream : Fin 2) (body : UnitaryCircuit gates oracles
      (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum) :
    (program capacity stream body).eventTrace = body.eventTrace :=
  ((streamPlacement capacity stream).place_eventTrace (suffixProgram capacity body)).trans
    (suffixProgram_eventTrace capacity body)

lemma program_quantumTime {gates : GateModel} {oracles : OracleModel} (capacity : Nat)
    (stream : Fin 2) (body : UnitaryCircuit gates oracles
      (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum) :
    (program capacity stream body).evaluatedEventDepth Resource.Event.quantumDuration =
      body.evaluatedEventDepth Resource.Event.quantumDuration :=
  ((streamPlacement capacity stream).place_evaluatedEventDepth _
    Resource.Event.quantumDuration).trans
    (suffixProgram_quantumTime capacity body)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
