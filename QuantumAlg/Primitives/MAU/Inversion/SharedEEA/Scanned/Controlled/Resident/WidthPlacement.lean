/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Frame
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Registers.Total
import all QuantumAlg.Components.Encoded.BitGates.WirePlacement.Subsystem
import all QuantumAlg.Components.Encoded.BitGates.StateEquality
import all QuantumAlg.Components.BinaryLabelEncoding
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement

/-!
# Complete resident-frame placement at an independently supplied carrier width

Each intrinsic work word retains its first n physical payload positions and
places its three tail positions after the carrier's w payload positions.
Ordinary binary metadata and numerator words instead align at equal numeric
significance. All original flags and pool systems have explicit positions.
The unselected carrier systems form an arbitrary retained complement.

This construction places a supplied actual intrinsic body. In particular,
width-dependent reuse and complete Work2 reversal must already occur inside
that body; neither operation is commuted through the wire injection.
-/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentWidthPlacement

noncomputable section

open QuantumAlg.EncodedBit

/-- Payload and the three original tail systems retain their separate physical roles. -/
def extendedWord {small large : Nat} (within : small ≤ large) :
    Fin (small + 3) ↪ Fin (large + 3) where
  toFun index :=
    if payload : index.val < small then ⟨index.val, by omega⟩
    else ⟨large + (index.val - small), by have bound := index.isLt; omega⟩
  inj' := by
    intro left right same
    have scalar := congrArg Fin.val same
    dsimp only at scalar
    by_cases leftPayload : left.val < small <;>
      by_cases rightPayload : right.val < small
    · simp only [dite_eq_left leftPayload, dite_eq_left rightPayload] at scalar
      exact Fin.ext scalar
    · simp only [dite_eq_left leftPayload, dite_eq_right rightPayload] at scalar
      omega
    · simp only [dite_eq_right leftPayload, dite_eq_left rightPayload] at scalar
      omega
    · simp only [dite_eq_right leftPayload, dite_eq_right rightPayload] at scalar
      apply Fin.ext
      omega

lemma extendedWord_payload {small large : Nat} (within : small ≤ large)
    (index : Fin small) :
    (extendedWord within ⟨index.val, by have bound := index.isLt; omega⟩).val = index.val := by
  change ((extendedWord within).toFun
    ⟨index.val, by have bound := index.isLt; omega⟩).val = index.val
  simp only [extendedWord, dite_eq_left index.isLt]

lemma extendedWord_padding {small large : Nat} (within : small ≤ large) (index : Fin 3) :
    (extendedWord within ⟨small + index.val, by have bound := index.isLt; omega⟩).val =
      large + index.val := by
  have outside : ¬small + index.val < small := by omega
  change ((extendedWord within).toFun
    ⟨small + index.val, by have bound := index.isLt; omega⟩).val = large + index.val
  simp only [extendedWord, dite_eq_right outside, Nat.add_sub_cancel_left]

/-- Big-endian binary fields retain their actual numerical bit significance. -/
def binaryWord {small large : Nat} (within : small ≤ large) : Fin small ↪ Fin large where
  toFun index := ⟨large - small + index.val, by have bound := index.isLt; omega⟩
  inj' := by
    intro left right same
    apply Fin.ext
    have scalar := congrArg Fin.val same
    dsimp only at scalar
    omega

lemma binaryWord_value {small large : Nat} (within : small ≤ large) (index : Fin small) :
    (binaryWord within index).val = large - small + index.val := rfl

private lemma sumMap_injective {Left Right TargetLeft TargetRight : Type}
    (left : Left ↪ TargetLeft) (right : Right ↪ TargetRight) :
    Function.Injective (Sum.map left right) := by
  intro first second same
  cases first with
  | inl first =>
      cases second with
      | inl second => exact congrArg Sum.inl (left.injective (Sum.inl.inj same))
      | inr second => cases same
  | inr first =>
      cases second with
      | inl second => cases same
      | inr second => exact congrArg Sum.inr (right.injective (Sum.inr.inj same))

/-- Append disjoint physical block injections, without executing a SWAP. -/
def append {left right targetLeft targetRight : Nat}
    (first : Fin left ↪ Fin targetLeft) (second : Fin right ↪ Fin targetRight) :
    Fin (left + right) ↪ Fin (targetLeft + targetRight) :=
  (finSumFinEquiv.symm.toEmbedding.trans
    ⟨Sum.map first second, sumMap_injective first second⟩).trans finSumFinEquiv.toEmbedding

/-- Both work words, four lengths, five flags, full pool, numerator and C/N/W are placed. -/
def frameWires {small large : Nat} (within : small ≤ large) :
    Fin (ControlledResidentFrame.encoding small).width ↪
      Fin (ControlledResidentFrame.encoding large).width := by
  let word := extendedWord within
  let length := binaryWord (Nat.size_le_size within)
  let pair := append length length
  let flags := append (append (Function.Embedding.refl (Fin 1))
    (Function.Embedding.refl (Fin 1)))
    (append (Function.Embedding.refl (Fin 1)) (Function.Embedding.refl (Fin 1)))
  let controls := append flags (Function.Embedding.refl (Fin 1))
  let registers := append (append word word) (append (append pair pair) controls)
  let address := binaryWord (Nat.add_le_add_right (Nat.size_le_size within) 1)
  let pool := append address (append address (Function.Embedding.refl (Fin 1)))
  let scanned := append registers pool
  let selectors := append (Function.Embedding.refl (Fin 1))
    (append (Function.Embedding.refl (Fin 1)) (Function.Embedding.refl (Fin 1)))
  exact append (append scanned (binaryWord within)) selectors

def subsystem {small large : Nat} (within : small ≤ large) :
    WireSubsystem (ControlledResidentFrame.encoding small)
      (ControlledResidentFrame.encoding large) where
  wires := frameWires within

private lemma bool_total : Function.Surjective BinaryLabelEncoding.bool.encode := by
  intro label
  obtain ⟨value, rfl⟩ := finTwoEquiv.symm.surjective label
  refine ⟨value, ?_⟩
  cases value <;> rfl

lemma pool_encoding_total (wordWidth : Nat) :
    Function.Surjective (poolEncoding wordWidth).encode :=
  Scanned.product_total _ _ BitVec.equivFin.toEquiv.surjective
    (Scanned.product_total _ _ BitVec.equivFin.toEquiv.surjective bool_total)

lemma flags_encoding_total : Function.Surjective ControlledResidentFrame.flagsEncoding.encode :=
  Scanned.product_total _ _ bool_total (Scanned.product_total _ _ bool_total bool_total)

lemma encoding_total (wordWidth : Nat) :
    Function.Surjective (ControlledResidentFrame.encoding wordWidth).encode :=
  Scanned.product_total _ _
    (Scanned.product_total _ _ (Scanned.encoding_surjective wordWidth)
      (fun label => ⟨label, rfl⟩)) flags_encoding_total

abbrev Complement {small large : Nat} (within : small ≤ large) :=
  Fin (2 ^ (subsystem within).complementWidth)

def full {small large : Nat} (within : small ≤ large) :=
  (subsystem within).full (encoding_total small) (encoding_total large)

def source {small large : Nat} (within : small ≤ large)
    (state : ControlledResidentFrame.Data large) : ControlledResidentFrame.Data small :=
  ((full within).grouping state).1

def complement {small large : Nat} (within : small ≤ large)
    (state : ControlledResidentFrame.Data large) : Complement within :=
  ((full within).grouping state).2

def assemble {small large : Nat} (within : small ≤ large)
    (state : ControlledResidentFrame.Data small) (saved : Complement within) :
    ControlledResidentFrame.Data large :=
  (full within).grouping.symm (state, saved)

def ket (wordWidth : Nat) (state : ControlledResidentFrame.Data wordWidth) :
    NormalizedVector
      (QubitLayout.canonical
        (ControlledResidentFrame.encoding wordWidth).width).toQuantum.register :=
  NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
    ((ControlledResidentFrame.encoding wordWidth).encode state))

/-- The actual target lens names the declared carrier wire, independently of any assembled state. -/
def carrierBit {small large : Nat} (within : small ≤ large)
    (bit : EncodedBit (ControlledResidentFrame.encoding small)) :
    EncodedBit (ControlledResidentFrame.encoding large) :=
  fullBit (encoding_total large) (frameWires within bit.wire)

lemma source_read {small large : Nat} (within : small ≤ large)
    (bit : EncodedBit (ControlledResidentFrame.encoding small))
    (state : ControlledResidentFrame.Data large) :
    bit.get (source within state) = (carrierBit within bit).get state :=
  (subsystem within).full_source_read (encoding_total small) (encoding_total large)
    bit (carrierBit within bit) rfl state

/-- Actual selected readouts identify the full source; no complement value is assumed. -/
lemma source_eq_of_readouts {small large : Nat} (within : small ≤ large)
    (state : ControlledResidentFrame.Data large) (intrinsic : ControlledResidentFrame.Data small)
    (reads : ∀ bit : EncodedBit (ControlledResidentFrame.encoding small),
      (carrierBit within bit).get state = bit.get intrinsic) :
    source within state = intrinsic := by
  apply state_eq_of_get_eq (encoding_total small)
  intro bit
  exact (source_read within bit state).trans (reads bit)

/-- Reassembly is derived from the caller's actual source readout and its own whole complement. -/
lemma eq_assemble_of_source {small large : Nat} (within : small ≤ large)
    (state : ControlledResidentFrame.Data large) (intrinsic : ControlledResidentFrame.Data small)
    (same : source within state = intrinsic) :
    state = assemble within intrinsic (complement within state) := by
  apply (full within).grouping.injective
  rw [assemble, Equiv.apply_symm_apply]
  exact Prod.ext same rfl

lemma assemble_source_complement {small large : Nat} (within : small ≤ large)
    (state : ControlledResidentFrame.Data large) :
    assemble within (source within state) (complement within state) = state :=
  (full within).grouping.symm_apply_apply state

variable {gates : GateModel} {oracles : OracleModel}

/-- Only actual wire placement and an identity on the existing complement wrap this body. -/
def place {small large : Nat} (within : small ≤ large)
    (body : UnitaryCircuit gates oracles
      (QubitLayout.canonical (ControlledResidentFrame.encoding small).width).toQuantum) :
    UnitaryCircuit gates oracles
      (QubitLayout.canonical (ControlledResidentFrame.encoding large).width).toQuantum :=
  (subsystem within).program (encoding_total small) (encoding_total large) body

/-- Any exact intrinsic ket law survives actual placement beside the complete complement. -/
lemma apply_of_intrinsic {small large : Nat} (within : small ≤ large)
    (body : UnitaryCircuit gates oracles
      (QubitLayout.canonical (ControlledResidentFrame.encoding small).width).toQuantum)
    (environment : oracles.Interpretation)
    (initial final : ControlledResidentFrame.Data small) (saved : Complement within)
    (actual : body.applyNormalized environment (ket small initial) = ket small final) :
    (place within body).applyNormalized environment (ket large (assemble within initial saved)) =
      ket large (assemble within final saved) := by
  have retained := UnitaryCircuit.Realizes.onBinaryPrefix_applyNormalized_encoded_ket_of_eq
    (ControlledResidentFrame.encoding small)
    (BinaryLabelEncoding.finIdentity (subsystem within).complementWidth)
    body initial final saved actual
  have placed := (full within).place_ket_of_eq _ _ _ retained
  simpa only [place, WireSubsystem.program, full, assemble, ket,
    BinaryLabelEncoding.finIdentity_width] using placed

/-- The supplied caller state itself is acted on after its actual source readouts are proved. -/
lemma apply_at_source {small large : Nat} (within : small ≤ large)
    (body : UnitaryCircuit gates oracles
      (QubitLayout.canonical (ControlledResidentFrame.encoding small).width).toQuantum)
    (environment : oracles.Interpretation) (state : ControlledResidentFrame.Data large)
    (final : ControlledResidentFrame.Data small)
    (actual : body.applyNormalized environment (ket small (source within state)) =
      ket small final) :
    (place within body).applyNormalized environment (ket large state) =
      ket large (assemble within final (complement within state)) := by
  have placed := apply_of_intrinsic within body environment
    (source within state) final (complement within state) actual
  rw [assemble_source_complement] at placed
  exact placed

lemma place_eventTrace {small large : Nat} (within : small ≤ large)
    (body : UnitaryCircuit gates oracles
      (QubitLayout.canonical (ControlledResidentFrame.encoding small).width).toQuantum) :
    (place within body).eventTrace = body.eventTrace :=
  (subsystem within).program_eventTrace (encoding_total small) (encoding_total large) body

lemma place_quantumTime {small large : Nat} (within : small ≤ large)
    (body : UnitaryCircuit gates oracles
      (QubitLayout.canonical (ControlledResidentFrame.encoding small).width).toQuantum)
    (duration : Resource.Event (.quantum gates oracles) → Nat) :
    (place within body).evaluatedEventDepth duration = body.evaluatedEventDepth duration :=
  (subsystem within).program_evaluatedEventDepth
    (encoding_total small) (encoding_total large) body duration

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentWidthPlacement
