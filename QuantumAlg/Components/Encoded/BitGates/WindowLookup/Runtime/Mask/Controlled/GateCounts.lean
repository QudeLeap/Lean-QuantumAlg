/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Pass.Counts
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.PhaseRow

/-! # Full pathwise native gate budgets for fixed controlled masks -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

open Execution Execution.ClassicalWorkspace MaskParallel

noncomputable section

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

private def pivotCost (focus : AlgorithmGate.Coordinate) (phase : Bool) : Nat :=
  (if focus = .cnot then 1 else 0) + if phase ∧ focus = .singleQubit then 2 else 0

namespace MaskPivot

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {count : Nat}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (control : EncodedBit encoding) (target : Fin count → EncodedBit encoding)
  (outside : ∀ index, control.wire ≠ (target index).wire)
  (flags : Fin count → CInputRef ctx .bit)

private lemma gateCost_le (phase : Bool) (focus : AlgorithmGate.Coordinate)
    (path : (code (oracles := oracles) (services := services)
      physical sameWires control target outside flags phase).Path) :
    gateCost focus (code physical sameWires control target outside flags phase) path ≤
      (if 0 < count then pivotCost focus phase else 0) := by
  by_cases present : 0 < count
  · simp only [present, ite_true]
    have native (index : Fin count) (selected :
        (selectedGate (oracles := oracles) (services := services)
          physical sameWires control target outside phase index).Path) :
        gateCost focus (selectedGate physical sameWires control target outside phase index)
          selected ≤ pivotCost focus phase := by
      change ResourcePool.weightedCount (gateWeight focus)
        (ResourcePool.ofList ((gate physical sameWires control target outside phase
          index).eventTrace
          BitWord.model services)) ≤ _
      unfold gate
      rw [unitaryOfEqualWires_trace]
      cases phase <;> cases focus <;> exact Nat.le_refl _
    exact MaskSelection.weighted_le flags _ _ _ (gateWeight focus) _
      native (fun _ => Nat.zero_le _) path
  · have empty : (List.ofFn id : List (Fin count)) = [] :=
      List.length_eq_zero_iff.mp (by simp [Nat.eq_zero_of_not_pos present])
    rw [ite_eq_right present]
    exact selection_empty focus flags _ _ empty path

end MaskPivot

namespace MaskLoad

private lemma code_gateCost_zero {width : Nat} (source : CInputRef ctx (.unsignedWord width))
    (output : Fin width → CWriteRef ctx .bit) (focus : AlgorithmGate.Coordinate)
    (path : (code (oracles := oracles) (services := services) source output).Path) :
    gateCost focus (code source output) path = 0 := by
  have zeroRange (count : Nat)
      (step : Fin count → Circuit (MaskParallel.Model oracles services) ctx ctx false)
      (zero : ∀ index path, gateCost focus (step index) path = 0)
      (selected : (Circuit.forRange count step).Path) :
      gateCost focus (Circuit.forRange count step) selected = 0 := by
    induction count with
    | zero => rfl
    | succ count ih =>
        let tail := Circuit.forRange count (fun index => step index.succ)
        change (step 0).Path × tail.Path at selected
        exact (gateCost_seq focus (step 0) tail selected).trans
          (congrArg₂ Nat.add (zero 0 selected.1)
            (ih _ (fun index => zero index.succ) selected.2))
  exact zeroRange width (copy source output) (fun _ _ => rfl) path

end MaskLoad

namespace MaskControlled

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx width)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes width)) (distinct : cells.Distinct)
  (selector : EncodedBit encoding) (target : Fin width → EncodedBit encoding)
  (outside : ∀ index, selector.wire ≠ (target index).wire) (height : Nat)

private def controlledGateLimit (width : Nat) (focus : AlgorithmGate.Coordinate)
    (phase : Bool) : Nat :=
  (if focus = .cnot then 2 * width - 1 else 0) +
    if 0 < width ∧ phase ∧ focus = .singleQubit then 2 else 0

/-- Both passes and the real pivot fit the original native mask budget on every path. -/
lemma controlled_gateCost_le (focus : AlgorithmGate.Coordinate) (phase : Bool)
    (path : (controlled (oracles := oracles) (services := services) physical sameWires
      placement cells distinct selector target outside height phase).Path) :
    gateCost focus (controlled physical sameWires placement cells distinct selector target
      outside height phase) path ≤ controlledGateLimit width focus phase := by
  unfold controlled at path ⊢
  obtain ⟨before, center, after⟩ := path
  rw [gateCost_seq, gateCost_seq]
  dsimp only [Prod.fst, Prod.snd]
  have forward := allocatedPass_gateCount_le placement cells distinct height true phase focus before
  have backward := allocatedPass_gateCount_le placement cells distinct height false phase focus
    after
  rw [← gateCost_eq_count] at forward backward
  have middle := MaskPivot.gateCost_le physical sameWires selector target outside (flags cells)
    phase focus center
  have total := Nat.add_le_add forward (Nat.add_le_add middle backward)
  refine total.trans ?_
  by_cases nonempty : 0 < width
  · cases focus <;> cases phase <;>
      simp only [controlledGateLimit, pivotCost, gateWeight, nonempty, and_true,
        ite_true, ite_false, Bool.false_eq_true, reduceCtorEq,
        and_false, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add] <;> omega
  · have empty : width = 0 := Nat.eq_zero_of_not_pos nonempty
    cases focus <;> cases phase <;> simp [controlledGateLimit, empty, gateWeight]

/-- The captured real table word is copied classically and adds no native quantum gate. -/
lemma fromRow_gateCost_le (source : CInputRef ctx (.unsignedWord width))
    (focus : AlgorithmGate.Coordinate)
    (path : (fromRow (oracles := oracles) (services := services) physical sameWires placement
      cells distinct selector target outside height source).Path) :
    gateCost focus (fromRow physical sameWires placement cells distinct selector target
      outside height source) path ≤ controlledGateLimit width focus false := by
  unfold fromRow at path ⊢
  obtain ⟨copied, later⟩ := path
  rw [gateCost_seq]
  dsimp only [Prod.fst, Prod.snd]
  rw [MaskLoad.code_gateCost_zero, Nat.zero_add]
  exact controlled_gateCost_le physical sameWires placement cells distinct selector target
    outside height focus false later

end MaskControlled

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
