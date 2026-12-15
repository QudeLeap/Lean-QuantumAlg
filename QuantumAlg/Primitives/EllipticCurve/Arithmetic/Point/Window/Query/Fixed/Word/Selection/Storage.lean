/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Storage

/-! # A width-only space allowance for both feedback implementations -/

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

/-- The copy bank is reused by the word fold. A bit-only query needs no word registers. -/
def selectedScratch (width : Nat) : SpacePool .quantum :=
  match width with
  | extra + 3 => WordPhase.scratchSpace extra
  | small => ((copyShapes small).map SpacePool.ofShape).sum

lemma selectedScratch_classical (width : Nat) :
    SpacePool.count .classicalBits (selectedScratch width) =
      if width < 3 then width else (passes (width - 3) + 3) * width := by
  match width with
  | 0 | 1 | 2 => rfl
  | extra + 3 =>
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    exact scratch_classical extra

lemma selectedScratch_quantum (width : Nat) (dim : ℕ+) :
    SpacePool.count (.quantumSystems dim) (selectedScratch width) = 0 := by
  match width with
  | 0 | 1 | 2 => rfl
  | extra + 3 => exact scratch_quantum extra dim

private lemma copies_selected (width : Nat) :
    ((copyShapes width).map (SpacePool.ofShape (kind := .quantum))).sum ≤
      selectedScratch width := by
  match width with
  | 0 | 1 | 2 => exact le_rfl
  | extra + 3 => exact copies_le

private lemma bit_peak :
    ∀ path : (scopedCircuit (services := services) p bank wires roles different results
      separate body).Path,
    (scopedCircuit p bank wires roles different results separate body).peakResidentSpace path ≤
      selectedScratch width + ctx.residentSpace :=
  fun path => (scoped_peakResidentSpace_le p bank wires roles different results separate
    body path).trans (add_le_add (copies_selected width) le_rfl)

lemma selected_peak :
    ∀ path : (selected (services := services) p bank wires roles different results separate
      body).Path,
    (selected p bank wires roles different results separate body).peakResidentSpace path ≤
      selectedScratch width + ctx.residentSpace := by
  match width with
  | 0 | 1 | 2 => exact bit_peak p bank wires roles different results separate body
  | extra + 3 =>
    by_cases ok : WordPhase.affordable extra lowWidth highRemaining = true
    · rw [selected_branch, ite_eq_left ok]
      exact query_peak p bank wires roles different results separate body
    · rw [selected_branch, ite_eq_right ok]
      exact bit_peak p bank wires roles different results separate body

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word
