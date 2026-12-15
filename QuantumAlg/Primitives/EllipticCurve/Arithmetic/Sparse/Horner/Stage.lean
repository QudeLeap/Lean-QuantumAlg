/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Selection

/-! # Actual multiplier-bit latch and complete selected native addition before reuse -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

variable (params : Parameters) {Saved : Type} (saved : BinaryLabelEncoding Saved)
  (port : MultiplierPort params saved) (outer : EncodedBit saved)
  (outerMultiplier : (operandSavedBit params saved outer).wire ≠
    (operandMultiplierBit params saved port).wire)

def stageGates : List (GateSpec (operandEncoding params saved)) :=
  Selection.gates (operandSavedBit params saved outer) (operandMultiplierBit params saved port)
    (operandLatchBit params saved) outerMultiplier (operandSaved_latch_ne params saved outer)
    (operandMultiplier_latch_ne params saved port) (operandAdditionGates params saved)

def stageProgram : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (operandEncoding params saved).width).toQuantum :=
  Selection.program (operandSavedBit params saved outer) (operandMultiplierBit params saved port)
    (operandLatchBit params saved) outerMultiplier (operandSaved_latch_ne params saved outer)
    (operandMultiplier_latch_ne params saved port) (operandAdditionGates params saved)

private lemma latch_step (source target : Word params) (reduction latch work : Bool)
    (retained : Saved) :
    toffoliStep (operandSavedBit params saved outer) (operandMultiplierBit params saved port)
        (operandLatchBit params saved)
        ((((source, target), reduction), (latch, work)), retained) =
      ((((source, target), reduction),
        (latch ^^ (outer.get retained && operandMultiplierValue params saved port source retained),
          work)), retained) := by
  rw [toffoliStep, operandSavedBit_get, operandMultiplierBit_get]
  change (if outer.get retained && operandMultiplierValue params saved port source retained then
      (operandLatchBit params saved).flip
        ((((source, target), reduction), (latch, work)), retained)
    else ((((source, target), reduction), (latch, work)), retained)) = _
  cases selected : outer.get retained && operandMultiplierValue params saved port source retained
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    rfl
  · simp only [↓reduceIte, operandLatchBit_flip, Bool.xor_true]
    rfl

lemma stage_clean_canonical (source target : Word params)
    (sourceCanonical : Canonical params source) (targetCanonical : Canonical params target)
    (retained : Saved) :
    stepList (stageGates params saved port outer outerMultiplier)
        ((((source, target), false), (false, false)), retained) =
      ((((source, if outer.get retained && operandMultiplierValue params saved port source retained
          then modularSumWord params source target else target), false), (false, false)),
        retained) := by
  let selected := outer.get retained && operandMultiplierValue params saved port source retained
  let result := if selected then modularSumWord params source target else target
  let latch := toffoliStep (operandSavedBit params saved outer)
    (operandMultiplierBit params saved port) (operandLatchBit params saved)
  have computed : latch ((((source, target), false), (false, false)), retained) =
      ((((source, target), false), (selected, false)), retained) :=
    (latch_step params saved port outer source target false false false retained).trans
      (congrArg (fun bit : Bool => ((((source, target), false), (bit, false)), retained))
        (Bool.false_xor selected))
  have body := operandAddition_clean_canonical params saved source target sourceCanonical
    targetCanonical selected retained
  have cleared : latch ((((source, result), false), (selected, false)), retained) =
      ((((source, result), false), (false, false)), retained) :=
    (latch_step params saved port outer source result false selected false retained).trans
      (congrArg (fun bit : Bool => ((((source, result), false), (bit, false)), retained))
        (Bool.xor_self selected))
  have actual := Selection.gates_step (operandSavedBit params saved outer)
    (operandMultiplierBit params saved port) (operandLatchBit params saved) outerMultiplier
    (operandSaved_latch_ne params saved outer) (operandMultiplier_latch_ne params saved port)
    (operandAdditionGates params saved) ((((source, target), false), (false, false)), retained)
  have afterBody := (congrArg (stepList (operandAdditionGates params saved)) computed).trans body
  exact actual.trans ((congrArg latch afterBody).trans cleared)

lemma stage_realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (operandEncoding params saved)
      (stageProgram params saved port outer outerMultiplier) environment
      (stepList (stageGates params saved port outer outerMultiplier)) :=
  Selection.realizes (operandSavedBit params saved outer) (operandMultiplierBit params saved port)
    (operandLatchBit params saved) outerMultiplier (operandSaved_latch_ne params saved outer)
    (operandMultiplier_latch_ne params saved port) (operandAdditionGates params saved) environment

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner
