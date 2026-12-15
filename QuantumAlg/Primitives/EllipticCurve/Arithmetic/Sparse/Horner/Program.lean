/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.HornerScan
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Multiplier
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Stage
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Doubling
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.OfFn

/-! # Actual public-width Horner tree with w selected additions and w-1 unconditional doublings -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner

noncomputable section

open QuantumAlg.MAU.Multiplication.HornerScan (scan)

open QuantumAlg.EncodedBit GateSpec

variable (params : Parameters) (odd : modulus params % 2 = 1)
  {Saved : Type} (saved : BinaryLabelEncoding Saved)
  (multiplier : QuantumMultiplier params saved) (outer : EncodedBit saved)
  (outerMultiplier : ∀ index,
    (operandSavedBit params saved outer).wire ≠
      (operandMultiplierBit params saved (multiplier.ports index)).wire)

def highIndex (params : Parameters) (index : Fin (width params)) : Fin (width params) := index.rev

def cleanRoundProgram (index : Fin (width params)) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (operandEncoding params saved).width).toQuantum :=
  if index.val = 0 then
    stageProgram params saved (multiplier.ports (highIndex params index)) outer
      (outerMultiplier (highIndex params index))
  else UnitaryCircuit.seq (operandDoublingProgram params odd saved)
    (stageProgram params saved (multiplier.ports (highIndex params index)) outer
      (outerMultiplier (highIndex params index)))

def cleanRoundStep (index : Fin (width params)) (state : OperandRegisters params Saved) :
    OperandRegisters params Saved :=
  if index.val = 0 then
    stepList (stageGates params saved (multiplier.ports (highIndex params index)) outer
      (outerMultiplier (highIndex params index))) state
  else stepList (stageGates params saved (multiplier.ports (highIndex params index)) outer
    (outerMultiplier (highIndex params index)))
      (stepList (operandDoublingGates params odd saved) state)

private lemma round_realizes {Data : Type} (encoding : BinaryLabelEncoding Data)
    (layout : QubitLayout encoding.width) (environment : OracleModel.empty.Interpretation)
    (first : Prop) [Decidable first]
    (doubling addition : UnitaryCircuit AlgorithmGate.model .empty layout.toQuantum)
    (doubleStep addStep : Data → Data)
    (doubleLaw : UnitaryCircuit.Realizes encoding doubling environment doubleStep)
    (addLaw : UnitaryCircuit.Realizes encoding addition environment addStep) :
    UnitaryCircuit.Realizes encoding
      (if first then addition else UnitaryCircuit.seq doubling addition) environment
      (fun state => if first then addStep state else addStep (doubleStep state)) := by
  by_cases selected : first
  · simpa only [selected, ↓reduceIte] using addLaw
  · simpa only [selected, ↓reduceIte] using UnitaryCircuit.Realizes.seq doubleLaw addLaw

lemma cleanRound_realizes (index : Fin (width params))
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (operandEncoding params saved)
      (cleanRoundProgram params odd saved multiplier outer outerMultiplier index) environment
      (cleanRoundStep params odd saved multiplier outer outerMultiplier index) :=
  round_realizes (operandEncoding params saved) (QubitLayout.canonical _) environment
    (index.val = 0)
    (operandDoublingProgram params odd saved)
    (stageProgram params saved (multiplier.ports (highIndex params index)) outer
      (outerMultiplier (highIndex params index)))
    (stepList (operandDoublingGates params odd saved))
    (stepList (stageGates params saved (multiplier.ports (highIndex params index)) outer
      (outerMultiplier (highIndex params index))))
    (realizesList (QubitLayout.canonical _) .empty
      (operandDoublingGates params odd saved) environment)
    (stage_realizes params saved _ outer _ environment)

def cleanProgram : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (operandEncoding params saved).width).toQuantum :=
  scan (UnitaryCircuit.identity AlgorithmGate.model .empty
        (QubitLayout.canonical (operandEncoding params saved).width).toQuantum)
        UnitaryCircuit.seq (operandDoublingProgram params odd saved) (width params)
        (fun i => stageProgram params saved (multiplier.ports i.rev) outer (outerMultiplier i.rev))

lemma cleanProgram_fold :
    cleanProgram params odd saved multiplier outer outerMultiplier =
      (List.ofFn (cleanRoundProgram params odd saved multiplier outer outerMultiplier)).foldr
        UnitaryCircuit.seq (UnitaryCircuit.identity AlgorithmGate.model .empty
          (QubitLayout.canonical (operandEncoding params saved).width).toQuantum) := rfl

def cleanStep : OperandRegisters params Saved → OperandRegisters params Saved :=
  UnitaryCircuit.Realizes.stepList
    (List.ofFn (cleanRoundStep params odd saved multiplier outer outerMultiplier))

private lemma realizes_ofFn {Data : Type} (encoding : BinaryLabelEncoding Data)
    (layout : QubitLayout encoding.width) (environment : OracleModel.empty.Interpretation)
    {count : Nat} (programs : Fin count →
      UnitaryCircuit AlgorithmGate.model .empty layout.toQuantum)
    (steps : Fin count → Data → Data)
    (laws : ∀ index, UnitaryCircuit.Realizes encoding (programs index) environment (steps index)) :
    UnitaryCircuit.Realizes encoding
      ((List.ofFn programs).foldr UnitaryCircuit.seq
        (UnitaryCircuit.identity AlgorithmGate.model .empty layout.toQuantum)) environment
      (UnitaryCircuit.Realizes.stepList (List.ofFn steps)) := by
  apply UnitaryCircuit.Realizes.appendList
  apply List.forall₂_of_length_eq_of_get
  · simp only [List.length_ofFn]
  · intro index leftBound rightBound
    simp only [List.get_ofFn]
    exact laws _

/-- The full actual Horner tree retains phases and every original coordinate on all labels. -/
lemma clean_realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (operandEncoding params saved)
      (cleanProgram params odd saved multiplier outer outerMultiplier) environment
      (cleanStep params odd saved multiplier outer outerMultiplier) :=
  realizes_ofFn (operandEncoding params saved) (QubitLayout.canonical _) environment
    (cleanRoundProgram params odd saved multiplier outer outerMultiplier)
    (cleanRoundStep params odd saved multiplier outer outerMultiplier)
    (fun index => cleanRound_realizes params odd saved multiplier outer outerMultiplier
      index environment)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner
