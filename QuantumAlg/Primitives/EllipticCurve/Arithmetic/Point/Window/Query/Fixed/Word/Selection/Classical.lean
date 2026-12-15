/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Resources

/-! # Classical cost of the feedback actually selected for a given width -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word

open Execution ClassicalWorkspace Gate.ClassicalMask RuntimeParity.Word

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {width lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (p : CycleParameters encoding ctx width lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wires : p.physical.toQuantum.wires = bank.layout.wires)
  (roles : ∀ i, (p.parity i).role = .workspace)
  (different : Function.Injective (fun i => (p.parity i).key))
  (results : Function.Injective (fun i => (p.output i).key))
  (separate : ∀ i, (p.output i).key ≠ p.mask.key)

variable (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)

def bitLimits (width low high : Nat) : Nat × Nat :=
  let copies := 2 * 2 ^ (high + low) * width
  let rows := 2 ^ (high + 1) * 2 ^ low * (2 * width + 1)
  (copies + rows, copies + (1 + rows))

def wordLimits (extra low high : Nat) : Nat × Nat :=
  let width := extra + 3
  let rows := 2 * 2 ^ (high + low) * (width + (5 + 2 * passes extra))
  (rows + (1 + width + Workspace.seedCost extra),
    rows + (1 + 2 * width + Workspace.seedCost extra))

def selectedLimits (width low high : Nat) : Nat × Nat :=
  match width with
  | extra + 3 =>
    if WordPhase.affordable extra low high then wordLimits extra low high
    else bitLimits (extra + 3) low high
  | small => bitLimits small low high

def selectedFloor (width low high : Nat) : Nat := (selectedLimits width low high).1

def selectedCeiling (width low high : Nat) : Nat := (selectedLimits width low high).2

private lemma bit_classical :
    ∀ path : (scopedCircuit (services := services) p bank wires roles different results
      separate body).Path,
    let cost := ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((scopedCircuit p bank wires roles different results separate body).resourcePool path)
    (bitLimits width lowWidth highRemaining).1 ≤ cost ∧
      cost ≤ (bitLimits width lowWidth highRemaining).2 :=
  fun path =>
    ⟨classicalFloor_le_scoped_classicalOperations p bank wires roles different results
       separate body path,
     scoped_classicalOperations_le p bank wires roles different results separate body path⟩

lemma selected_classical :
    ∀ path : (selected (services := services) p bank wires roles different results separate
      body).Path,
    let cost := ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((selected p bank wires roles different results separate body).resourcePool path)
    selectedFloor width lowWidth highRemaining ≤ cost ∧
      cost ≤ selectedCeiling width lowWidth highRemaining := by
  match width with
  | 0 | 1 | 2 => exact bit_classical p bank wires roles different results separate body
  | extra + 3 =>
    rw [selected_branch, selectedFloor, selectedCeiling, selectedLimits]
    by_cases ok : WordPhase.affordable extra lowWidth highRemaining = true
    · rw [ite_eq_left ok, ite_eq_left ok]
      exact query_classical p bank wires roles different results separate body
    · rw [ite_eq_right ok, ite_eq_right ok]
      exact bit_classical p bank wires roles different results separate body

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word
