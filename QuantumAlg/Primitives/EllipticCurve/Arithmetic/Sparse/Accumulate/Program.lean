/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.HornerScan
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Multiplier
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Program
import all QuantumAlg.Components.Encoded.BitGates.IterationLaws

/-!
# Actual quantum multiply-accumulate with complete source restoration

The fixed low-to-high schedule pays public-width bit-latched selected additions,
width-minus-one unconditional source doublings and their actual inverses.
The accumulator need not be zero. The separate original multiplier word
is read before borrowing and restored by each complete selected-add stage.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate

noncomputable section

open QuantumAlg.MAU.Multiplication.HornerScan (scan)

open QuantumAlg.EncodedBit GateSpec Horner

variable (params : Parameters) (odd : modulus params % 2 = 1)
  {Saved : Type} (saved : BinaryLabelEncoding Saved)
  (multiplier : (RetainedMultiplier params) saved) (outer : EncodedBit saved)
  (outerMultiplier : ∀ index,
    ((operandSavedBit params) saved outer).wire ≠
      ((operandMultiplierBit params) saved (.retained (multiplier.bits index))).wire)

def forwardRoundProgram (index : Fin (width params)) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical ((operandEncoding params) saved).width).toQuantum :=
  if index.val = 0 then (stageProgram params) saved (.retained (multiplier.bits index)) outer
    (outerMultiplier index)
  else UnitaryCircuit.seq ((sourceDoublingProgram params odd) saved)
    ((stageProgram params) saved (.retained (multiplier.bits index)) outer (outerMultiplier index))

def forwardRoundStep (index : Fin (width params)) (state : (OperandRegisters params) Saved) :
    (OperandRegisters params) Saved :=
  if index.val = 0 then stepList ((stageGates params) saved (.retained (multiplier.bits index))
    outer
    (outerMultiplier index)) state
  else stepList ((stageGates params) saved (.retained (multiplier.bits index)) outer
    (outerMultiplier index)) ((sourceDoublingStep params odd) saved state)

lemma forwardRound_realizes (index : Fin (width params))
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes ((operandEncoding params) saved)
      ((forwardRoundProgram params odd) saved multiplier outer outerMultiplier index) environment
      ((forwardRoundStep params odd) saved multiplier outer outerMultiplier index) :=
  Horner.round_realizes ((operandEncoding params) saved) (QubitLayout.canonical _) environment
    (index.val = 0) ((sourceDoublingProgram params odd) saved)
    ((stageProgram params) saved (.retained (multiplier.bits index)) outer (outerMultiplier index))
    ((sourceDoublingStep params odd) saved)
    (stepList ((stageGates params) saved (.retained (multiplier.bits index)) outer
      (outerMultiplier index)))
    ((sourceDoubling_realizes params odd) saved environment) ((stage_realizes params) saved _
    outer _ environment)

def forwardProgram : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical ((operandEncoding params) saved).width).toQuantum :=
  scan (UnitaryCircuit.identity AlgorithmGate.model .empty
        (QubitLayout.canonical (operandEncoding params saved).width).toQuantum)
        UnitaryCircuit.seq (sourceDoublingProgram params odd saved) (width params)
        (fun i => stageProgram params saved (.retained (multiplier.bits i)) outer
          (outerMultiplier i))

lemma forwardProgram_fold :
    forwardProgram params odd saved multiplier outer outerMultiplier =
      (List.ofFn (forwardRoundProgram params odd saved multiplier outer outerMultiplier)).foldr
        UnitaryCircuit.seq (UnitaryCircuit.identity AlgorithmGate.model .empty
          (QubitLayout.canonical ((operandEncoding params) saved).width).toQuantum) := rfl

def forwardStep : (OperandRegisters params) Saved → (OperandRegisters params) Saved :=
  UnitaryCircuit.Realizes.stepList
    (List.ofFn ((forwardRoundStep params odd) saved multiplier outer outerMultiplier))

lemma forward_realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes ((operandEncoding params) saved)
      ((forwardProgram params odd) saved multiplier outer outerMultiplier) environment
      ((forwardStep params odd) saved multiplier outer outerMultiplier) :=
  Horner.realizes_ofFn ((operandEncoding params) saved) (QubitLayout.canonical _) environment
    ((forwardRoundProgram params odd) saved multiplier outer outerMultiplier)
    ((forwardRoundStep params odd) saved multiplier outer outerMultiplier)
    (fun index => (forwardRound_realizes params odd) saved multiplier outer outerMultiplier index
    environment)

/-- All original source doublings are undone by the complete actual inverse program. -/
def restorationProgram : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical ((operandEncoding params) saved).width).toQuantum :=
  UnitaryCircuit.iterate ((width params) - 1) ((inverseSourceDoublingProgram params odd) saved)

def program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical ((operandEncoding params) saved).width).toQuantum :=
  UnitaryCircuit.seq ((forwardProgram params odd) saved multiplier outer outerMultiplier)
    ((restorationProgram params odd) saved)

def fullStep (state : (OperandRegisters params) Saved) : (OperandRegisters params) Saved :=
  ((inverseSourceDoublingStep params odd) saved)^[(width params) - 1]
    ((forwardStep params odd) saved multiplier outer outerMultiplier state)

private lemma restored_realizes {Data : Type} (encoding : BinaryLabelEncoding Data)
    (layout : QubitLayout encoding.width) (environment : OracleModel.empty.Interpretation)
    (first inverse : UnitaryCircuit AlgorithmGate.model .empty layout.toQuantum)
    (firstStep inverseStep : Data → Data) (count : Nat)
    (firstLaw : UnitaryCircuit.Realizes encoding first environment firstStep)
    (inverseLaw : UnitaryCircuit.Realizes encoding inverse environment inverseStep) :
    UnitaryCircuit.Realizes encoding
      (UnitaryCircuit.seq first (UnitaryCircuit.iterate count inverse)) environment
      (fun state => inverseStep^[count] (firstStep state)) :=
  UnitaryCircuit.Realizes.seq (firstStep := firstStep) (secondStep := inverseStep^[count])
    firstLaw (inverseLaw.iterate count)

/-- Full phase-exact native semantics includes complete inverse source restoration. -/
lemma realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes ((operandEncoding params) saved)
      ((program params odd) saved multiplier outer outerMultiplier) environment
      ((fullStep params odd) saved multiplier outer outerMultiplier) :=
  restored_realizes ((operandEncoding params) saved) (QubitLayout.canonical _) environment
    ((forwardProgram params odd) saved multiplier outer outerMultiplier)
    ((inverseSourceDoublingProgram params odd) saved)
    ((forwardStep params odd) saved multiplier outer outerMultiplier) ((inverseSourceDoublingStep
    params odd) saved)
    ((width params) - 1) ((forward_realizes params odd) saved multiplier outer outerMultiplier
    environment)
    ((inverseSourceDoubling_realizes params odd) saved environment)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate
