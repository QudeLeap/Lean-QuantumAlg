/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Space
public import QuantumAlg.Core.Base.Accounting.ResourcePool
public import QuantumAlg.Core.Base.Accounting.Space

import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Construction
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed.Space
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Space
import all QuantumAlg.Core.Execution.Trace.Composition

/-!
# Actual complete live storage of runtime order finding

The independent budget includes all source qubits and result bits, the
retained option, and the finite recovery scratch peak. Resident and auxiliary
proofs retain both actual borrowed input words in their original storage roles.
-/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint

noncomputable section

/-- Extra finite-recovery scratch charged on top of the retained sample. -/
def recoveryBits (t width : Nat) : Nat :=
  9 * (t + 1) + 2 * width + 4 + max (t + 1) (8 * width + 2)

/-- Independent source, final-result and finite-recovery live capacity. -/
public def spaceBudget (t width : Nat) : SpacePool .quantum :=
  Sampling.Native.spaceBudget t width +
    SpacePool.ofShape (.bits (t + 2 + recoveryBits t width))

open ClassicalRoutines.OrderRecovery.Native.Runtime

/-- Historical total allowance, with the borrowed modulus paid by the smaller scratch peak. -/
public def residentSpaceBudget (t width : Nat) : SpacePool .quantum :=
  spaceBudget t width + (baseContext width).residentSpace

private lemma sample_resident_eq (t width : Nat) :
    (samplingPost t width).residentSpace =
      Sampling.Native.spaceBudget t width + (pre width).residentSpace := by
  exact Sampling.Native.Framed.post_residentSpace (pre width)
    (pre_quantumWires width) t width

private lemma sample_auxiliary_eq (t width : Nat) :
    (samplingPost t width).auxiliarySpace =
      Sampling.Native.spaceBudget t width + (pre width).auxiliarySpace := by
  exact Sampling.Native.Framed.post_auxiliarySpace (pre width)
    (pre_quantumWires width) t width

private lemma final_resident_eq (t width : Nat) (fits : t ≤ 2 * width) :
    (post t width).residentSpace + SpacePool.ofShape (.bits (actualExtraClassicalBits width t)) =
      residentSpaceBudget t width := by
  have actual : t + 1 ≤ 7 * width + 1 := by omega
  have original : t + 1 ≤ 8 * width + 2 := by omega
  rw [post, RuntimeCtx.residentSpace_addRetained, sample_resident_eq, pre,
    RuntimeCtx.residentSpace_addBorrowedInput]
  ext axis
  cases axis <;> simp [residentSpaceBudget, spaceBudget, outputShape, SpacePool.ofShape,
    actualExtraClassicalBits, recoveryBits, max_eq_right actual, max_eq_right original]
  omega

private lemma final_auxiliary_eq (t width : Nat) :
    (post t width).auxiliarySpace + SpacePool.ofShape (.bits (recoveryBits t width)) =
      spaceBudget t width + (pre width).auxiliarySpace := by
  rw [post, RuntimeCtx.auxiliarySpace_addRetained, sample_auxiliary_eq]
  ext axis
  cases axis <;> simp [spaceBudget, outputShape, SpacePool.ofShape]
  omega

private lemma sample_resident_le (t width : Nat) (fits : t ≤ 2 * width) :
    Sampling.Native.spaceBudget t width + (pre width).residentSpace ≤
      residentSpaceBudget t width := by
  rw [← sample_resident_eq]
  have retained : (samplingPost t width).residentSpace ≤ (post t width).residentSpace := by
    rw [post, RuntimeCtx.residentSpace_addRetained]
    exact le_add_self
  exact retained.trans ((le_add_of_nonneg_right zero_le).trans_eq
    (final_resident_eq t width fits))

private lemma sample_auxiliary_le (t width : Nat) :
    Sampling.Native.spaceBudget t width + (pre width).auxiliarySpace ≤
      spaceBudget t width + (pre width).auxiliarySpace := by
  intro axis
  change Sampling.Native.spaceBudget t width axis + (pre width).auxiliarySpace axis ≤
    (Sampling.Native.spaceBudget t width axis +
      SpacePool.ofShape (.bits (t + 2 + recoveryBits t width)) axis) +
      (pre width).auxiliarySpace axis
  omega

/-- At each admitted phase width, every syntactic path fits the original resident limit. -/
lemma code_resident_le (t width : Nat) (fits : t ≤ 2 * width) (path : (code t width).Path) :
    (code t width).peakResidentSpace path ≤ residentSpaceBudget t width := by
  change (Circuit.seq (samplingCode t width)
    (Circuit.seq (Circuit.retain (model := Sampling.Native.Framed.model t width)
      (samplingPost t width) (resultKey t width)
      (outputShape t) (resultFresh t width))
      (recoveryCode t width))).Path at path
  change (Circuit.seq (samplingCode t width)
    (Circuit.seq (Circuit.retain (model := Sampling.Native.Framed.model t width)
      (samplingPost t width) (resultKey t width)
      (outputShape t) (resultFresh t width))
      (recoveryCode t width))).peakResidentSpace path ≤ _
  rw [Circuit.peakResidentSpace_seq]
  apply SpacePool.max_le
  · exact (Sampling.Native.Framed.code_residentSpace (pre width)
        (pre_quantumWires width) t width path.1).trans
      (sample_resident_le t width fits)
  · rw [Circuit.peakResidentSpace_seq]
    apply SpacePool.max_le
    · rw [Circuit.peakResidentSpace_retain]
      exact (le_add_of_nonneg_right zero_le).trans_eq
        (final_resident_eq t width fits)
    · exact (ClassicalRoutines.OrderRecovery.Native.Runtime.nativeRecovery_into_resident_le
        (model := Sampling.Native.Framed.model t width)
        (modulusInput t width) (baseInput t width) (sampleInput t width)
        (resultRef t width) path.2.2).trans_eq (final_resident_eq t width fits)

/-- Auxiliary storage keeps both original borrowed inputs outside new scratch. -/
lemma code_auxiliary_le (t width : Nat) (path : (code t width).Path) :
    (code t width).peakAuxiliarySpace path ≤
      spaceBudget t width + (pre width).auxiliarySpace := by
  change (Circuit.seq (samplingCode t width)
    (Circuit.seq (Circuit.retain (model := Sampling.Native.Framed.model t width)
      (samplingPost t width) (resultKey t width)
      (outputShape t) (resultFresh t width))
      (recoveryCode t width))).Path at path
  change (Circuit.seq (samplingCode t width)
    (Circuit.seq (Circuit.retain (model := Sampling.Native.Framed.model t width)
      (samplingPost t width) (resultKey t width)
      (outputShape t) (resultFresh t width))
      (recoveryCode t width))).peakAuxiliarySpace path ≤ _
  rw [Circuit.peakAuxiliarySpace_seq]
  apply SpacePool.max_le
  · exact (Sampling.Native.Framed.code_auxiliarySpace (pre width)
        (pre_quantumWires width) t width path.1).trans
      (sample_auxiliary_le t width)
  · rw [Circuit.peakAuxiliarySpace_seq]
    apply SpacePool.max_le
    · rw [Circuit.peakAuxiliarySpace_retain]
      exact (le_add_of_nonneg_right zero_le).trans_eq
        (final_auxiliary_eq t width)
    · refine (ClassicalRoutines.OrderRecovery.Native.Runtime.nativeRecovery_into_auxiliary_le
        (model := Sampling.Native.Framed.model t width)
        (modulusInput t width) (baseInput t width) (sampleInput t width)
        (resultRef t width) path.2.2).trans ?_
      rw [← final_auxiliary_eq]
      intro axis
      cases axis
      · have squeeze := max_le_max (Nat.le_refl (t + 1)) (show 7 * width + 1 ≤
          8 * width + 2 by omega)
        simp [actualExtraClassicalBits, recoveryBits, SpacePool.ofShape]
        omega
      · simp [SpacePool.ofShape]

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint
