/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop
import all QuantumAlg.Core.Execution.Measurement.Cells

/-! # Exact retained storage of the paid capacity-Shor attempts -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop

open Execution

noncomputable section

/-- One physical sample, its complete parameter, and packed and finite outcomes. -/
private def retainedSpace (width : Nat) : SpacePool .quantum :=
  SpacePool.ofShape (.bits (22 * width + 1))

private lemma finite_two_width : Nat.clog 2 2 = 1 := by decide

private lemma heads_space (width : Nat) :
    (2 * width) • SpacePool.ofShape (.finite 2) +
      (SpacePool.ofShape (.bits (2 * width)) +
        (SpacePool.ofShape (ParameterShape width) +
          SpacePool.ofShape (Sampler.Capacity.SampleShape width))) = retainedSpace width := by
  apply SpacePool.ext
  intro axis
  cases axis with
  | classicalBits =>
      simp only [Pi.add_apply, Pi.smul_apply, SpacePool.ofShape, retainedSpace, CShape.bitWidth,
        ParameterShape, Sampler.Capacity.SampleShape, residueProposalCount, PNat.val_ofNat,
        finite_two_width, Nat.nsmul_eq_mul]
      omega
  | quantumSystems dimension =>
      simp only [Pi.add_apply, Pi.smul_apply, SpacePool.ofShape, retainedSpace, smul_zero, add_zero]

/-- Each actual retained attempt contributes exactly the fixed source-width encoding. -/
lemma next_residentSpace (ctx : RuntimeCtx .quantum) (width : Nat) :
    (next ctx width).residentSpace = retainedSpace width + ctx.residentSpace := by
  rw [next, MeasurementCells.context_residentSpace]
  unfold CapacityObservation.packedContext parameterized sampled
  simp only [RuntimeCtx.residentSpace_addRetained]
  rw [← heads_space]
  ac_rfl

/-- Since all actual additions are owned, the same increment is charged to auxiliary space. -/
lemma next_auxiliarySpace (ctx : RuntimeCtx .quantum) (width : Nat) :
    (next ctx width).auxiliarySpace = retainedSpace width + ctx.auxiliarySpace := by
  rw [next, MeasurementCells.context_auxiliarySpace]
  unfold CapacityObservation.packedContext parameterized sampled
  simp only [RuntimeCtx.auxiliarySpace_addRetained]
  rw [← heads_space]
  ac_rfl

/-- Every completed capacity round is still live in the final resident context. -/
lemma context_residentSpace (ctx : RuntimeCtx .quantum) (width count : Nat) :
    (context ctx width count).residentSpace = count • retainedSpace width + ctx.residentSpace := by
  induction count generalizing ctx with
  | zero => simp only [context, zero_nsmul, zero_add]
  | succ count induction =>
      rw [context, induction, next_residentSpace, succ_nsmul]
      ac_rfl

/-- Closed native workspaces vanish, and every actual retained source result remains charged. -/
lemma context_auxiliarySpace (ctx : RuntimeCtx .quantum) (width count : Nat) :
    (context ctx width count).auxiliarySpace =
      count • retainedSpace width + ctx.auxiliarySpace := by
  induction count generalizing ctx with
  | zero => simp only [context, zero_nsmul, zero_add]
  | succ count induction =>
      rw [context, induction, next_auxiliarySpace, succ_nsmul]
      ac_rfl

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop
