/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

import all QuantumAlg.Util.EllipticCurve.DLP
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.Model
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.Window
import all QuantumAlg.Util.EllipticCurve.FullRange.Branch
import all QuantumAlg.Util.EllipticCurve.FullRange.StrictWindow
import all QuantumAlg.Util.FiniteCyclicDLP.SecretInput
import all QuantumAlg.Util.FinPow
import all
  QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.Persistent.Correctness
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Decode

/-! # The paid nearest verifier reads the actual paired window outcomes -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

noncomputable section

open Execution QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open ClassicalRoutines.FiniteCyclicDLP.RawRecovery
open ClassicalRoutines.EllipticCurve ClassicalAlgorithms.EllipticCurve ClassicalAlgorithms.Modular
open FullRange
open FiniteCyclicDLP.Canonical.Probability (SecretInput)

variable {ctx : RuntimeCtx .quantum} {width : Nat}

/-- Reversed references to the two retained streams form the one paid decoder input. -/
def pairedRecoveryInput (results : BitPosition width → CWriteRef ctx (.finite 2)) :
    CInputRef ctx (.fixedVector (width + width) (.finite 2)) :=
  .fixedVector (Fin.addCases
    (fun position => .storage (results (0, position.rev)).toCStorageRef)
    (fun position => .storage (results (1, position.rev)).toCStorageRef))

/-- The two decoded frequencies come from the same complete Store. -/
def recoveryBranch (results : BitPosition width → CWriteRef ctx (.finite 2)) (store : Store ctx) :
    Branch width :=
  (Decode.storedFrequency results 0 store, Decode.storedFrequency results 1 store)

private lemma stored_decode_bits (results : BitPosition width → CWriteRef ctx (.finite 2))
    (stream : Fin 2) (store : Store ctx) :
    (Native.measuredDecodeInput (store.read (Decode.input results stream))).bits =
      ClassicalAlgorithms.TerminalDecode.encodeBits .bigEndian
        (Decode.storedFrequency results stream store) := by
  have decoded := Decode.windowDecode_frequency_input results stream store
    (Decode.storedFrequency results stream store) (by
      intro position
      rw [Decode.storedFrequency, Partner.qftPartner_frequencyBits_decode,
        Decode.windowDecode_storedStream_coordinate]
      cases store.read (.storage (results (stream, position)).toCStorageRef)
      rfl)
  exact congrArg (fun value : ClassicalAlgorithms.TerminalDecode.Input width => value.bits) decoded

private lemma paired_preparationInput (results : BitPosition width → CWriteRef ctx (.finite 2))
    (store : Store ctx) :
    Native.preparationInput (store.read (pairedRecoveryInput results)) =
      .bits (ClassicalAlgorithms.TerminalDecode.encodeBits .bigEndian
        (prodEquiv (recoveryBranch results store))) := by
  apply congrArg CShape.Value.bits
  funext index
  refine Fin.addCases (m := width) (n := width) (fun position => ?_)
    (fun position => ?_) index
  · have left := congrFun (stored_decode_bits results 0 store) position
    change decide ((store.read (Fin.addCases _ _ (position.castAdd width))).toFin.val = 1) =
      (prodEquiv (recoveryBranch results store)).val.testBit (position.castAdd width).rev.val
    rw [Fin.addCases_left]
    change decide ((store.read (.storage (results (0, position.rev)).toCStorageRef)).toFin.val =
      1) = (prodEquiv (recoveryBranch results store)).val.testBit
          (position.castAdd width).rev.val
    have offset : (position.castAdd width).rev.val = width + position.rev.val := by
      simp only [Fin.val_rev, Fin.val_castAdd]
      omega
    rw [offset, prodEquiv_testBit_left]
    exact left
  · have right := congrFun (stored_decode_bits results 1 store) position
    change decide ((store.read (Fin.addCases _ _ (position.natAdd width))).toFin.val = 1) =
      (prodEquiv (recoveryBranch results store)).val.testBit (position.natAdd width).rev.val
    rw [Fin.addCases_right]
    have offset : (position.natAdd width).rev.val = position.rev.val := by
      simp only [Fin.val_rev, Fin.val_natAdd]
      omega
    rw [offset, prodEquiv_testBit_right]
    exact right

private lemma paired_decodedTerminal (results : BitPosition width → CWriteRef ctx (.finite 2))
    (store : Store ctx) :
    decodedTerminal (Native.preparationInput (store.read (pairedRecoveryInput results))) =
      (prodEquiv (recoveryBranch results store)).val := by
  rw [paired_preparationInput]
  exact congrArg Fin.val (ClassicalAlgorithms.TerminalDecode.eval_encodeBits .bigEndian _)

/-- The exact raw inputs to the paid nearest scaling step are the two actual frequencies. -/
lemma pairedRecoveryInput_raw (results : BitPosition width → CWriteRef ctx (.finite 2))
    (store : Store ctx) :
    let input := Native.preparationInput (store.read (pairedRecoveryInput results))
    leftRaw input = (recoveryBranch results store).1.val ∧
      rightRaw input = (recoveryBranch results store).2.val := by
  constructor
  · rw [leftRaw, paired_decodedTerminal]
    simpa only [Equiv.symm_apply_apply] using
      (prodEquiv_symm_fst_val (prodEquiv (recoveryBranch results store))).symm
  · rw [rightRaw, paired_decodedTerminal]
    simpa only [Equiv.symm_apply_apply] using
      (prodEquiv_symm_snd_val (prodEquiv (recoveryBranch results store))).symm

/-- The native verifier's eligibility predicate for this certified instance. -/
def instanceSampleAccepted {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth) (modulus : ModulusSpec (scalarWidth + 4)) :
    CShape.Value (.fixedVector ((scalarWidth + 4) + (scalarWidth + 4)) (.finite 2)) → Prop :=
  CandidateCheck.Native.Nearest.SampleAccepted witness.curve modulus
    witness.instanceData.basePoint.toMathlib witness.instanceData.targetPoint.toMathlib

private lemma witness_secret_scalar_eq_target {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (input : SecretInput (ECDLP.Canonical.problem witness.instanceData)) :
    input.secret.val • witness.instanceData.basePoint.toMathlib =
      witness.instanceData.targetPoint.toMathlib := by
  have power : witness.instanceData.basePoint.toGroupPoint ^ input.secret.val =
      witness.instanceData.targetPoint.toGroupPoint := input.target_eq_generator_pow
  exact (Source.groupPoint_pow_toMathlib witness.curve _ _).symm.trans
    (congrArg GroupPoint.toMathlib power)

private lemma wordOfNat_zmod_val {order width : Nat} [NeZero order] (secret : ZMod order)
    (fits : order ≤ 2 ^ width) :
    (CShape.wordOfNat width secret.val).toNat = secret.val := by
  have bounded := (ZMod.val_lt secret).trans_le fits
  rw [CShape.wordOfNat_val, CShape.wordModulus, Nat.mod_eq_of_lt bounded]

private lemma outputCellsInput_eq_outputs {scalarWidth : Nat}
    (modulus : ModulusSpec scalarWidth)
    (sample : CShape.Value (.fixedVector (scalarWidth + scalarWidth) (.finite 2)))
    (left right : Nat)
    (leftRead : leftRaw (Native.preparationInput sample) = left)
    (rightRead : rightRaw (Native.preparationInput sample) = right) :
    Nearest.outputCellsInput modulus (Native.preparationInput sample) =
      Nearest.outputCells modulus left right := by
  unfold Nearest.outputCellsInput Nearest.normalizeInput Nearest.outputCells
  rw [leftRead, rightRead]

private lemma sampleAccepted_of_verified_cells {capacity scalarWidth : Nat}
    (curve : CurveSpec capacity) (modulus : ModulusSpec scalarWidth)
    (base target : Pure.Point curve)
    (sample : CShape.Value (.fixedVector (scalarWidth + scalarWidth) (.finite 2)))
    (candidate : CShape.Word scalarWidth)
    (cells : Nearest.outputCellsInput modulus (Native.preparationInput sample) =
      .product (.bit true) (.product candidate (.bit true)))
    (groupCheck : candidate.toNat • base = target) :
    CandidateCheck.Native.Nearest.SampleAccepted curve modulus base target sample := by
  unfold CandidateCheck.Native.Nearest.SampleAccepted
  dsimp only
  rw [cells]
  exact ⟨groupCheck, rfl, rfl⟩

/-- These exact paid decoder values imply both flags and the original group check. -/
lemma sampleAccepted_of_recoverableWindow {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth) (modulus : ModulusSpec (scalarWidth + 4))
    (sameOrder : modulus.modulus = witness.instanceData.subgroupOrder)
    (input : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (sample : CShape.Value (.fixedVector ((scalarWidth + 4) + (scalarWidth + 4)) (.finite 2)))
    (branch : Branch (scalarWidth + 4))
    (left : leftRaw (Native.preparationInput sample) = branch.1.val)
    (right : rightRaw (Native.preparationInput sample) = branch.2.val)
    (accepted : recoverableWindow (scalarWidth + 4) input.secret branch) :
    instanceSampleAccepted witness modulus sample := by
  have recovered := FreeWidth.nearest_outputCells_of_recoverableWindow
    (ECDLP.Canonical.problem witness.instanceData) witness.instanceData.subgroupOrder_prime
    input modulus sameOrder branch accepted
  have views := outputCellsInput_eq_outputs modulus sample branch.1.val branch.2.val left right
  let : NeZero (ECDLP.Canonical.problem witness.instanceData).order :=
    ⟨(ECDLP.Canonical.problem witness.instanceData).order_ne_zero⟩
  have fits : witness.instanceData.subgroupOrder ≤ 2 ^ (scalarWidth + 4) :=
    witness.order_le_capacity.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have wordValue := wordOfNat_zmod_val input.secret fits
  have groupCheck := (congrArg (fun n : Nat => n • witness.instanceData.basePoint.toMathlib)
    wordValue).trans (witness_secret_scalar_eq_target witness input)
  exact sampleAccepted_of_verified_cells witness.curve modulus
    witness.instanceData.basePoint.toMathlib witness.instanceData.targetPoint.toMathlib
    sample _ (views.trans recovered) groupCheck


/-- A recoverable Store outcome passes the same paid candidate condition. -/
lemma pairedRecoveryInput_sampleAccepted {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth) (modulus : ModulusSpec (scalarWidth + 4))
    (sameOrder : modulus.modulus = witness.instanceData.subgroupOrder)
    (input : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (results : BitPosition (scalarWidth + 4) → CWriteRef ctx (.finite 2))
    (store : Store ctx)
    (accepted : recoverableWindow (scalarWidth + 4) input.secret
      (recoveryBranch results store)) :
    instanceSampleAccepted witness modulus (store.read (pairedRecoveryInput results)) :=
  sampleAccepted_of_recoverableWindow witness modulus sameOrder input _
    (recoveryBranch results store) (pairedRecoveryInput_raw results store).1
    (pairedRecoveryInput_raw results store).2 accepted

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
