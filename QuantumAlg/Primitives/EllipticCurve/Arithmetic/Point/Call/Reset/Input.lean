/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Reset
import all QuantumAlg.Core.Execution.Measurement.Cells.Frame

/-!
# Original structural inputs through the actual measured call reset

Only the real measurement destinations and the paid packed-mask cell are
written. Other complete structural reads survive each actual record. The
support theorem uses all original matrix fibers, without normalization or
selection of an outcome, and retains arbitrary external Reference systems.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call

noncomputable section

open Execution EncodedBit.WindowLookup
open scoped BigOperators

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

private lemma finiteOutput_key {ctx : RuntimeCtx .quantum} {dimension : ℕ+}
    (qubit : dimension = 2) (output : CWriteRef ctx (.finite 2)) :
    (finiteOutput qubit output).key = output.key := by
  cases qubit
  rfl

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {capacity : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (layout : Layout encoding capacity ctx) {shape : CShape} (input : CInputRef ctx shape)
  (outputsFree : ∀ index, (layout.results.output index).key ∉ input.storageKeys)
  (maskFree : layout.results.mask.key ∉ input.storageKeys)

include outputsFree maskFree

/-- Each actual reset record retains every bit and component of the original structural read. -/
lemma reset_record_read {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (path : ResetOutcome (services := services) layout) :
    (layout.results.directWordRecord (oracles := .empty) (services := services)
      (resetTarget layout) layout.physical layout.sameWires (layout.words .numerator)
      (wordDistinct layout .numerator) original path).1.read input = original.1.read input := by
  let readouts := resultReadouts layout.physical layout.sameWires
    (layout.words .numerator) layout.results.output
  have separated : ∀ item ∈ readouts, item.output.key ∉ input.storageKeys := by
    intro item member
    dsimp only [readouts, resultReadouts] at member
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
    simpa only [resultReadout, finiteOutput_key] using outputsFree index
  have measured := Circuit.writeMeasurementPath_read_input
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
    (classicalOracles := services) (allowAllocation := false)
    readouts input separated original.1 path
  change ((Circuit.writeMeasurementPath (gates := AlgorithmGate.model) (oracles := .empty)
    (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
    readouts original.1 path).applyOp
      (resultPackOp layout.results.output layout.results.mask)).read input = _
  exact (Store.read_write_of_not_mem_storageKeys _ layout.results.mask _ input maskFree).trans
    measured

/-- Positive reset output blocks inherit the original input property through their true fibers. -/
lemma reset_input_supported (property : CShape.Value shape → Prop)
    (environment : (Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (supported : ∀ original, 0 < (state.block original).mass →
      property (original.1.read input)) :
    ∀ returned, 0 < (((reset layout).execute environment Reference state).block returned).mass →
      property (returned.1.read input) := by
  intro returned positive
  by_contra absent
  have zeroBlock : ((reset layout).execute environment Reference state).block returned =
      DensityOperator.zero (Register.prod ctx.register Reference) := by
    apply DensityOperator.ext
    ext row column
    rw [reset_block_matrix layout environment state returned row column]
    change (∑ original, ∑ path, _) = 0
    apply Finset.sum_eq_zero
    intro original _
    by_cases present : 0 < (state.block original).mass
    · have proper := supported original present
      apply Finset.sum_eq_zero
      intro path _
      have different : layout.results.directWordRecord (oracles := .empty)
          (services := services) (resetTarget layout) layout.physical layout.sameWires
          (layout.words .numerator) (wordDistinct layout .numerator) original path ≠ returned := by
        intro same
        have reads := (congrArg (fun result => (result.1 : Store ctx).read input) same).symm.trans
          (reset_record_read layout input outputsFree maskFree original path)
        exact absent (Eq.mp (congrArg property reads.symm) proper)
      simp only [different, ite_false]
    · have zeroOriginal := DensityOperator.eq_zero_of_mass_eq_zero (state.block original)
        (le_antisymm (le_of_not_gt present) (state.block original).mass_nonneg)
      apply Finset.sum_eq_zero
      intro path _
      simp only [zeroOriginal, DensityOperator.zero_matrix, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.zero_apply, ite_self]
  have zeroMass : (((reset layout).execute environment Reference state).block returned).mass = 0 :=
    (congrArg DensityOperator.mass zeroBlock).trans DensityOperator.zero_mass
  exact (ne_of_gt positive) zeroMass

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call
