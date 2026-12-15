/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Literal.Scalar.Syntax
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Scalar.ClassicalSpace
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Scalar.QuantumSpace
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Scalar.Time

/-! # Literal space and time bounds for every original declared ECDLP round count -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Canonical.QueryModel.Recovery

open Execution

noncomputable section

variable {p : Nat} {E : PrimeFieldShortWeierstrass p}

private lemma resident_le_literal (I : ECDLPInstance E) :
    tailResidentBudget I ≤ declaredECCResident% (fieldWidth E) (scalarWidth I) := by
  apply SpacePool.le_iff_count.mpr
  intro axis
  cases axis with
  | classicalBits =>
      simpa [SpacePool.spacePool_count_ofCounts, Scalar.residentBits,
        Scalar.scratchBits, Scalar.coefficientBits] using (whole_memory_classical_scalar I).1
  | quantumSystems dimension =>
      rw [(whole_memory_quantum_coordinates I dimension).1, original_qubits_scalar]
      simp [SpacePool.spacePool_count_ofCounts, Scalar.qubits]

private lemma auxiliary_le_literal (I : ECDLPInstance E) :
    tailAuxiliaryBudget I ≤ declaredECCAuxiliary% (fieldWidth E) (scalarWidth I) := by
  apply SpacePool.le_iff_count.mpr
  intro axis
  cases axis with
  | classicalBits =>
      simpa [SpacePool.spacePool_count_ofCounts, Scalar.auxiliaryBits,
        Scalar.scratchBits, Scalar.coefficientBits] using (whole_memory_classical_scalar I).2
  | quantumSystems dimension =>
      rw [(whole_memory_quantum_coordinates I dimension).2, original_qubits_scalar]
      simp [SpacePool.spacePool_count_ofCounts, Scalar.qubits]

/-- The same complete code fits both literal inventories, including zero rounds. -/
lemma code_space_le_literal (I : ECDLPInstance E)
    (expansion : FiniteCyclicDLP.OrderExpansion I.subgroupOrder)
    (nontrivial : 2 ≤ (problem I).order) (count : Nat)
    (path : (code I expansion nontrivial count).Path) :
    (code I expansion nontrivial count).peakResidentSpace path ≤
        declaredECCResident% (fieldWidth E) (scalarWidth I) ∧
      (code I expansion nontrivial count).peakAuxiliarySpace path ≤
        declaredECCAuxiliary% (fieldWidth E) (scalarWidth I) :=
  ⟨(ecdlpRecovery_code_resident_le I expansion nontrivial count path).trans
      (resident_le_literal I),
    (ecdlpRecovery_code_auxiliary_le I expansion nontrivial count path).trans
      (auxiliary_le_literal I)⟩

/-- The same chronological bound applies to rational and real failure calibration. -/
lemma code_unitDepth_le_literal (I : ECDLPInstance E)
    (expansion : FiniteCyclicDLP.OrderExpansion I.subgroupOrder)
    (nontrivial : 2 ≤ (problem I).order) (count : Nat)
    (path : (code I expansion nontrivial count).Path) :
    (code I expansion nontrivial count).depth (fun _ => 1) path ≤
      declaredECCTime% (fieldWidth E) (scalarWidth I) count :=
  code_wholeRunDepth_scalar I expansion nontrivial count path

/-- Quantum time uses the same independent ceiling and the actual path. -/
lemma code_quantumTime_le_literal (I : ECDLPInstance E)
    (expansion : FiniteCyclicDLP.OrderExpansion I.subgroupOrder)
    (nontrivial : 2 ≤ (problem I).order) (count : Nat)
    (path : (code I expansion nontrivial count).Path) :
    (code I expansion nontrivial count).quantumTime path ≤
      declaredECCTime% (fieldWidth E) (scalarWidth I) count :=
  (Circuit.quantumTime_le_unitDepth _ path).trans
    (code_unitDepth_le_literal I expansion nontrivial count path)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Canonical.QueryModel.Recovery
