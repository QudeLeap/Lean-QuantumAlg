/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Accounting.Weighted
import all QuantumAlg.Core.Execution.Circuit.Weighted
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord
import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Correction.Fixed
import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Runtime
import all QuantumAlg.Primitives.MeasuredUncompute.ReusedProduct

/-!
# Actual finite-result selection of the reused product correction

The retained numerator outcomes directly select the existing X/A/Y
product, literal Z phases and that same product's adjoint. All gates act
on the original shared runtime frame. There is no packed output word,
supplied inverse oracle, or replacement arithmetic operator
[LYL+26, sec_point_add/sec_point_add.tex:85-105].
-/

namespace QuantumAlg.MeasuredUncompute.NumeratorCorrection

noncomputable section

variable {environment :
  (ExecutionModel.quantum AlgorithmGate.model .empty).Environment}

open Execution MAU.Inversion.SharedEEA EncodedBit.Word ProductPlacement

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

/-- The actual complete correction retains all three words and every shared EEA history wire. -/
lemma correction_physical (width : Nat) (_modulus : Fin (2 ^ width + 1))
    (_mask : Fin width → Bool) :
    (QubitLayout.canonical (frameEncoding width).width).systemIdx =
      List.range (frameEncoding width).width := by
  exact QubitLayout.canonical_systemIdx _

/-- Each stored finite vector indexes the actual existing native correction gate family. -/
def member (width : Nat) (modulus : Fin (2 ^ width + 1))
    (value : CShape.Value (.fixedVector width (.finite 2))) :
    UnitaryCircuit AlgorithmGate.model .empty (InverseRuntimeFrame.source width) :=
  ReusedProduct.correction width modulus (QubitReadouts.mask value)

/-- Compute, read the retained Z outcomes at each position, and undo the same product. -/
def code (width : Nat) (modulus : Fin (2 ^ width + 1)) :
    Circuit (.quantum AlgorithmGate.model .empty)
      (NumeratorMeasurement.context width) (NumeratorMeasurement.context width) :=
  Fixed.code width modulus

/-- Each real store block selects its own native member, tensored with the unchanged reference. -/
lemma code_reference (width : Nat) (modulus : Fin (2 ^ width + 1))
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (NumeratorMeasurement.context width) Reference
      (ClassicalOracleModel.empty.HiddenState × History)) :
    ((code width modulus).execute environment Reference state).quantumMarginal =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((NumeratorRuntime.program width
          (member width modulus (entry.1.read (NumeratorMeasurement.input width)))).matrix
            environment.quantum)
        (1 : UnitaryOperator Reference)).quantumMarginal :=
  Fixed.code_quantumMarginal width modulus environment state

/-- Every executed branch pays for its two actual product passes and selected Z corrections. -/
lemma code_budget (width : Nat) (modulus : Fin (2 ^ width + 1))
    (path : (code width modulus).Path) :
    (code width modulus).resourcePool path ≤ NativeProductCorrection.nativeBudget width :=
  Fixed.code_budget width modulus path

/-- Complete Store-filtered matrix of the same actual fixed correction. -/
lemma code_store_matrix (width : Nat) (modulus : Fin (2 ^ width + 1))
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (NumeratorMeasurement.context width) Reference
      (ClassicalOracleModel.empty.HiddenState × History))
    (stored : Store (NumeratorMeasurement.context width)) :
    (((code width modulus).execute environment Reference state).filterClassical
      (fun entry => entry.1 = stored)).quantumMarginal.matrix =
      (DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor
          ((NumeratorRuntime.program width
            (member width modulus (stored.read (NumeratorMeasurement.input width)))).matrix
              environment.quantum)
          (1 : UnitaryOperator Reference))
        (state.filterClassical (fun entry => entry.1 = stored)).quantumMarginal).matrix :=
  Fixed.store_matrix width modulus environment state stored

private lemma unit_weight_eq_card {model : ExecutionModel} (pool : ResourcePool model) :
    ResourcePool.weightedCount (fun _ => 1) pool = pool.card := by
  induction pool using Multiset.induction_on with
  | empty => rfl
  | cons event rest ih =>
      change (Multiset.map (fun _ => (1 : Nat)) (event ::ₘ rest)).sum = (event ::ₘ rest).card
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      change 1 + ResourcePool.weightedCount (fun _ => 1) rest = rest.card + 1
      rw [ih, Nat.add_comm]

/-- Every actual fixed phase path preserves the original unit-duration allowance. -/
lemma code_depth (width : Nat) (modulus : Fin (2 ^ width + 1))
    (path : (code width modulus).Path) :
    (code width modulus).depth (fun _ => 1) path ≤
      (NativeProductCorrection.nativeBudget width).card := by
  have actual := Circuit.depth_le_weightedCount_of_pool_le (code width modulus) (fun _ => 1)
    (NativeProductCorrection.nativeBudget width) path (code_budget width modulus path)
  rwa [unit_weight_eq_card] at actual

/-- The selected phases extend the chronology in place on the original runtime frame. -/
lemma code_visitedContexts (width : Nat) (modulus : Fin (2 ^ width + 1))
    (path : (code width modulus).Path) :
    (code width modulus).visitedContexts path =
      [NumeratorMeasurement.context width] ++
        (List.replicate (width + 1) (NumeratorMeasurement.context width) ++
          [NumeratorMeasurement.context width]) :=
  Fixed.code_visitedContexts width modulus path

end

end QuantumAlg.MeasuredUncompute.NumeratorCorrection
