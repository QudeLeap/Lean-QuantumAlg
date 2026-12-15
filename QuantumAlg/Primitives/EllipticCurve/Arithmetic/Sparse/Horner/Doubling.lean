/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Controlled.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Operands

/-! # Actual unconditional sparse doubling placed in the complete original Horner frame -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

variable (params : Parameters) (odd : modulus params % 2 = 1)
  {Saved : Type} (saved : BinaryLabelEncoding Saved)

def operandDoublingGates : List (GateSpec (operandEncoding params saved)) :=
  ((Doubling.doublingGates params odd).map (GateSpec.prodLeft Controlled.flagEncoding)).map
    (GateSpec.prodLeft saved)

def operandDoublingProgram : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (operandEncoding params saved).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (operandDoublingGates params odd saved)

lemma operandDoublingGates_step (state : OperandRegisters params Saved) :
    stepList (operandDoublingGates params odd saved) state =
      ((Doubling.doublingStep params odd state.1.1, state.1.2), state.2) := by
  rw [operandDoublingGates, stepList_prodLeft, stepList_prodLeft]
  rfl

/-- Both existing latch bits and the caller suffix are retained; source borrowing is dirty. -/
lemma operandDoubling_clean_canonical (source target : Word params)
    (canonical : Canonical params target) (latch work : Bool) (retained : Saved) :
    stepList (operandDoublingGates params odd saved)
        ((((source, target), false), (latch, work)), retained) =
      ((((source, Doubling.doubledWord params target), false), (latch, work)), retained) :=
  (operandDoublingGates_step params odd saved _).trans
    (congrArg (fun words : Registers params => ((words, (latch, work)), retained))
      (Doubling.doubling_clean_canonical params odd source target canonical))

lemma operandDoubling_realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (operandEncoding params saved) (operandDoublingProgram params odd saved)
      environment
      (fun state => ((Doubling.doublingStep params odd state.1.1, state.1.2), state.2)) :=
  realizesList_congrStep (QubitLayout.canonical _) .empty (operandDoublingGates params odd saved)
    (operandDoublingGates_step params odd saved) environment

def operandInverseDoublingGates : List (GateSpec (operandEncoding params saved)) :=
  ((Doubling.inverseDoublingGates params odd).map
    (GateSpec.prodLeft Controlled.flagEncoding)).map (GateSpec.prodLeft saved)

def operandInverseDoublingProgram : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (operandEncoding params saved).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (operandInverseDoublingGates params odd saved)

lemma operandInverseDoubling_restore (source target : Word params)
    (canonical : Canonical params target) (latch work : Bool) (retained : Saved) :
    stepList (operandInverseDoublingGates params odd saved)
        ((((source, Doubling.doubledWord params target), false), (latch, work)), retained) =
      ((((source, target), false), (latch, work)), retained) := by
  rw [operandInverseDoublingGates, stepList_prodLeft, stepList_prodLeft]
  exact congrArg (fun words : Registers params => ((words, (latch, work)), retained))
    (Doubling.inverseDoubling_doubledWord params odd source target canonical)

lemma operandDoubling_eventCost :
    (operandDoublingProgram params odd saved).eventCost =
      (Doubling.doublingProgram params odd).eventCost := by
  rw [operandDoublingProgram, programList_eventCost, operandDoublingGates,
    map_event_prodLeft, map_event_prodLeft, Doubling.doublingProgram, programList_eventCost]

/-- The complete native inverse pays the same event coordinates after original-frame placement. -/
lemma operandInverseDoubling_event_count
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty)) :
    ResourcePool.count focus (operandInverseDoublingProgram params odd saved).eventCost =
      ResourcePool.count focus (Doubling.doublingProgram params odd).eventCost := by
  simp only [operandInverseDoublingProgram, Doubling.doublingProgram, programList_eventCost,
    operandInverseDoublingGates, map_event_prodLeft, Doubling.inverseDoublingGates,
    List.map_reverse, ResourcePool.count_ofList, List.count_reverse]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner
