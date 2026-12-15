/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Schedule.Resources
import all QuantumAlg.Components.Encoded.BitGates.QuantumTime

/-! # Actual native duration with every original doubling and selected-add instruction -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

variable (params : Parameters) (odd : modulus params % 2 = 1)
  {Saved : Type} (saved : BinaryLabelEncoding Saved)
  (multiplier : QuantumMultiplier params saved) (outer : EncodedBit saved)
  (outerMultiplier : ∀ index,
    (operandSavedBit params saved outer).wire ≠
      (operandMultiplierBit params saved (multiplier.ports index)).wire)

lemma operandDoubling_quantumTime :
    (operandDoublingProgram params odd saved).evaluatedEventDepth Resource.Event.quantumDuration =
      (Doubling.doublingGates params odd).length := by
  have length : (operandDoublingGates params odd saved).length =
      (Doubling.doublingGates params odd).length := by
    rw [operandDoublingGates, List.length_map, List.length_map]
  exact (programList_quantumTime (QubitLayout.canonical _) .empty
    (operandDoublingGates params odd saved)).trans length

lemma operandInverseDoubling_quantumTime :
    (operandInverseDoublingProgram params odd saved).evaluatedEventDepth
        Resource.Event.quantumDuration = (Doubling.doublingGates params odd).length := by
  have length : (operandInverseDoublingGates params odd saved).length =
      (Doubling.doublingGates params odd).length := by
    rw [operandInverseDoublingGates, List.length_map, List.length_map,
      Doubling.inverseDoublingGates, List.length_reverse]
  exact (programList_quantumTime (QubitLayout.canonical _) .empty
    (operandInverseDoublingGates params odd saved)).trans length

lemma stage_quantumTime (port : MultiplierPort params saved) (separation) :
    (stageProgram params saved port outer separation).evaluatedEventDepth
        Resource.Event.quantumDuration =
      (Controlled.controlledAdditionGates params).length + 2 := by
  rw [stageProgram, Selection.program, programList_quantumTime, Selection.gates,
    List.length_append, List.length_append, List.length_cons, List.length_nil,
    operandAdditionGates, List.length_map]
  omega

private lemma depth_fold {count : Nat} {layout : QuantumLayout count}
    (programs : List (UnitaryCircuit AlgorithmGate.model .empty layout)) :
    (programs.foldr UnitaryCircuit.seq
        (UnitaryCircuit.identity AlgorithmGate.model .empty layout)).evaluatedEventDepth
          Resource.Event.quantumDuration =
      (programs.map (fun program =>
        program.evaluatedEventDepth Resource.Event.quantumDuration)).sum := by
  induction programs with
  | nil => rfl
  | cons first rest ih =>
      exact (UnitaryCircuit.evaluatedEventDepth_seq _ first _).trans
        (congrArg (fun amount =>
          first.evaluatedEventDepth Resource.Event.quantumDuration + amount) ih)

private lemma depth_ofFn {count : Nat} {layout : QuantumLayout count} {stages : Nat}
    (programs : Fin (stages + 1) → UnitaryCircuit AlgorithmGate.model .empty layout)
    (first rest : Nat)
    (laws : ∀ index, (programs index).evaluatedEventDepth Resource.Event.quantumDuration =
      if index.val = 0 then first else rest) :
    ((List.ofFn programs).foldr UnitaryCircuit.seq
        (UnitaryCircuit.identity AlgorithmGate.model .empty layout)).evaluatedEventDepth
          Resource.Event.quantumDuration = first + stages * rest := by
  refine (depth_fold (List.ofFn programs)).trans ?_
  rw [← List.ofFn_comp']
  exact Schedule.first_sum _ first rest laws

private lemma conditional_depth {count : Nat} {layout : QuantumLayout count}
    (first : Prop) [Decidable first]
    (doubling addition : UnitaryCircuit AlgorithmGate.model .empty layout)
    (doubleCount addCount : Nat)
    (doubleLaw : doubling.evaluatedEventDepth Resource.Event.quantumDuration = doubleCount)
    (addLaw : addition.evaluatedEventDepth Resource.Event.quantumDuration = addCount) :
    (if first then addition else UnitaryCircuit.seq doubling addition).evaluatedEventDepth
        Resource.Event.quantumDuration = if first then addCount else doubleCount + addCount := by
  by_cases selected : first
  · simpa only [selected, ↓reduceIte] using addLaw
  · simp only [selected, ↓reduceIte, UnitaryCircuit.evaluatedEventDepth_seq, doubleLaw, addLaw]

private lemma depth_ofFn_width {count : Nat} {layout : QuantumLayout count}
    {wordWidth : Nat} (positive : 0 < wordWidth)
    (programs : Fin wordWidth → UnitaryCircuit AlgorithmGate.model .empty layout)
    (first rest : Nat)
    (laws : ∀ index, (programs index).evaluatedEventDepth Resource.Event.quantumDuration =
      if index.val = 0 then first else rest) :
    ((List.ofFn programs).foldr UnitaryCircuit.seq
        (UnitaryCircuit.identity AlgorithmGate.model .empty layout)).evaluatedEventDepth
          Resource.Event.quantumDuration = first + (wordWidth - 1) * rest := by
  cases wordWidth with
  | zero => omega
  | succ stages => exact depth_ofFn programs first rest laws

private lemma round_quantumTime (index : Fin (width params)) :
    (cleanRoundProgram params odd saved multiplier outer outerMultiplier index).evaluatedEventDepth
        Resource.Event.quantumDuration =
      if index.val = 0 then (Controlled.controlledAdditionGates params).length + 2
      else (Doubling.doublingGates params odd).length +
        ((Controlled.controlledAdditionGates params).length + 2) :=
  conditional_depth (index.val = 0) (operandDoublingProgram params odd saved)
    (stageProgram params saved (multiplier.ports (highIndex params index)) outer
      (outerMultiplier (highIndex params index))) _ _
    (operandDoubling_quantumTime params odd saved) (stage_quantumTime params saved outer _ _)

/-- The duration is taken from the same complete native tree, including every cleanup gate. -/
lemma cleanProgram_quantumTime :
    (cleanProgram params odd saved multiplier outer outerMultiplier).evaluatedEventDepth
        Resource.Event.quantumDuration =
      width params * ((Controlled.controlledAdditionGates params).length + 2) +
      (width params - 1) * (Doubling.doublingGates params odd).length := by
  have positive : 0 < width params := by have enough := atLeastTwo params; omega
  have counted := depth_ofFn_width positive
    (cleanRoundProgram params odd saved multiplier outer outerMultiplier) _ _
    (round_quantumTime params odd saved multiplier outer outerMultiplier)
  have predecessor : width params - 1 + 1 = width params := by omega
  refine counted.trans ?_
  calc
    _ = (width params - 1 + 1) * ((Controlled.controlledAdditionGates params).length + 2) +
        (width params - 1) * (Doubling.doublingGates params odd).length := by ring
    _ = _ := by rw [predecessor]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner
