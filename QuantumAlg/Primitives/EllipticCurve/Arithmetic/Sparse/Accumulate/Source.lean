/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Doubling
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Controlled.Program
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Swap

/-!
# Actual source doubling beside an arbitrary original accumulator

The original two word roles are interchanged by static physical placement.
No SWAP is executed. The arbitrary accumulator supplies the dirty borrowing
and is restored in full. The complete actual inverse restores the source,
even when the outer multiply-accumulate selector was disabled.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition Horner

variable (params : Parameters) (odd : modulus params % 2 = 1)
  {Saved : Type} (saved : BinaryLabelEncoding Saved)

/-- Change only the static roles of the two original words, retaining every other wire. -/
def sourcePlacement : FullPlacement ((operandEncoding params) saved) ((operandEncoding params)
    saved) :=
  (((FullPlacement.prodSwap (BinaryLabelEncoding.finIdentity (width params))
    (BinaryLabelEncoding.finIdentity (width params))).appendRight
    BinaryLabelEncoding.bool).appendRight
      Controlled.flagEncoding).appendRight saved

/-- The semantic view attached to the same actual original physical ports. -/
def swapOperands (state : (OperandRegisters params) Saved) : (OperandRegisters params) Saved :=
  ((((state.1.1.1.2, state.1.1.1.1), state.1.1.2), state.1.2), state.2)

private lemma placement_step (action : (OperandRegisters params) Saved → (OperandRegisters
    params) Saved)
    (state : (OperandRegisters params) Saved) :
    ((sourcePlacement params) saved).step action state =
      (swapOperands params) (action ((swapOperands params) state)) := rfl

/-- Actual native doubling placed on the original source word. -/
def sourceDoublingProgram : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical ((operandEncoding params) saved).width).toQuantum :=
  ((sourcePlacement params) saved).place ((operandDoublingProgram params odd) saved)

def sourceDoublingStep (state : (OperandRegisters params) Saved) : (OperandRegisters params)
    Saved :=
  (swapOperands params) (stepList ((operandDoublingGates params odd) saved) ((swapOperands
    params) state))

lemma sourceDoubling_realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes ((operandEncoding params) saved) ((sourceDoublingProgram params odd)
    saved) environment
      ((sourceDoublingStep params odd) saved) :=
  UnitaryCircuit.Realizes.congrStep
    (((sourcePlacement params) saved).place_realizes
      (realizesList (QubitLayout.canonical _) .empty ((operandDoublingGates params odd) saved)
    environment))
    ((placement_step params) saved _)

/-- Source doubling restores the entire original arbitrary accumulator and caller frame. -/
lemma sourceDoubling_canonical (source target : (Word params)) (canonical : (Canonical params)
    source)
    (latch work : Bool) (retained : Saved) :
    (sourceDoublingStep params odd) saved ((((source, target), false), (latch, work)), retained) =
      (((((Doubling.doubledWord params) source, target), false), (latch, work)), retained) :=
  congrArg (swapOperands params)
    ((operandDoubling_clean_canonical params odd) saved target source canonical latch work retained)

/-- Every original forward gate occurs in the complete actual source-restoring inverse. -/
def inverseSourceDoublingProgram : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical ((operandEncoding params) saved).width).toQuantum :=
  ((sourcePlacement params) saved).place ((operandInverseDoublingProgram params odd) saved)

def inverseSourceDoublingStep (state : (OperandRegisters params) Saved) : (OperandRegisters
    params) Saved :=
  (swapOperands params) (stepList ((operandInverseDoublingGates params odd) saved) ((swapOperands
    params) state))

lemma inverseSourceDoubling_realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes ((operandEncoding params) saved) ((inverseSourceDoublingProgram
    params odd) saved)
      environment ((inverseSourceDoublingStep params odd) saved) :=
  (((sourcePlacement params) saved).place_realizes
    (realizesList (QubitLayout.canonical _) .empty ((operandInverseDoublingGates params odd) saved)
      environment)).congrStep ((placement_step params) saved _)

/-- Complete actual inverse restoration is valid with any current accumulator word. -/
lemma inverseSourceDoubling_restore (source target : (Word params)) (canonical : (Canonical
    params) source)
    (latch work : Bool) (retained : Saved) :
    (inverseSourceDoublingStep params odd) saved
        (((((Doubling.doubledWord params) source, target), false), (latch, work)), retained) =
      ((((source, target), false), (latch, work)), retained) :=
  congrArg (swapOperands params)
    ((operandInverseDoubling_restore params odd) saved target source canonical latch work retained)

/-- Static original-wire placement preserves the full forward native ledger. -/
lemma sourceDoubling_eventCost :
    ((sourceDoublingProgram params odd) saved).eventCost = (Doubling.doublingProgram params
    odd).eventCost :=
  (UnitaryCircuit.placeAt_eventCost _ _ _ _ _).trans ((operandDoubling_eventCost params odd) saved)

/-- Static placement preserves every actual inverse-doubling coordinate. -/
lemma inverseSourceDoubling_event_count
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty)) :
    ResourcePool.count focus (inverseSourceDoublingProgram params odd saved).eventCost =
      ResourcePool.count focus (Doubling.doublingProgram params odd).eventCost :=
  (congrArg (ResourcePool.count focus)
    (UnitaryCircuit.placeAt_eventCost _ _ _ _ _)).trans
      (operandInverseDoubling_event_count params odd saved focus)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate
