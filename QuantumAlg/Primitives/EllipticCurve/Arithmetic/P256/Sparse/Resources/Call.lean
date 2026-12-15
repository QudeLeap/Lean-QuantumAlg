/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.Sparse.Resources.Kernel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Resources.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.SharedEEA.Counts

/-! # Independent fixed P-256 bounds of the same actual complete Sparse Call -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentFrame

/-- Actual three-word frame plus the three original supplied suffix systems. -/
lemma p256_encoding_width : (encoding 256).width = 839 := by
  change (Scanned.encoding 256).width + 256 + (1 + (1 + 1)) = 839
  rw [Scanned.encoding_width]
  decide

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentFrame

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.SparseInstance
namespace CallNumbers
noncomputable section
open Execution EncodedBit MAU.Inversion.SharedEEA.Scanned
open Arithmetic.Point.Call
open Arithmetic.Point.Call.Sparse.Parameters

private lemma eea_pool (nontrivial : 1 < Arithmetic.Sparse.modulus parameters) :
    (ControlledResidentNormal.program (Arithmetic.Sparse.modulus parameters) nontrivial).eventCost =
      (ControlledParallel.program P256.modulus (by decide)).eventCost := by
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost,
    ControlledResidentNormal.program_eventTrace, ControlledResident.program_eventTrace,
    UnitaryCircuit.ofList_eventTrace_eq_eventCost]
  rfl

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : Arithmetic.Point.Call.Sparse.Parameters parameters 256 ctx)

lemma eea_toffoli_le : NativeResources.eeaCount physical .toffoli ≤ 210279839 := by
  unfold NativeResources.eeaCount
  rw [eea_pool]
  exact ControlledParallel.p256_program_toffoli_direct

lemma eea_cnot_le : NativeResources.eeaCount physical .cnot ≤ 149962185 := by
  unfold NativeResources.eeaCount
  rw [eea_pool]
  exact ControlledParallel.p256_program_cnot_direct

lemma eea_single : NativeResources.eeaCount physical .singleQubit = 62544356 := by
  unfold NativeResources.eeaCount
  rw [eea_pool]
  exact ControlledParallel.p256_program_singleQubit_direct

lemma eea_time_le : NativeResources.eeaTime physical ≤ 383077592 := by
  unfold NativeResources.eeaTime
  exact ((ControlledResidentNormal.program_quantumTime _ physical.nontrivial).trans
    (ControlledResident.program_quantumTime _ physical.nontrivial)).trans_le
      ControlledParallel.p256_program_quantumTime_direct

/-- Independent native limits for the fixed P-256 call and its public control width. -/
def gateBound (kind : Kind) (coordinate : AlgorithmGate.Coordinate) (width : Nat) : Nat :=
  match coordinate with
  | .toffoli => 474737453 + 4 * Control.PreciseResources.transferCount
      (if kind = .division then .temporary else .normal) .toffoli width
  | .cnot => 301982473 + 4 * Control.PreciseResources.transferCount
      (if kind = .division then .temporary else .normal) .cnot width
  | .singleQubit => 125478616 + 4 * Control.PreciseResources.transferCount
      (if kind = .division then .temporary else .normal) .singleQubit width

/-- The actual call's symbolic gate envelope fits the fixed P-256 number at its control width. -/
lemma callGateEnvelope_le (kind : Kind) (focus : AlgorithmGate.Coordinate) :
    NativeResources.bound physical kind focus ≤ gateBound kind focus physical.width := by
  cases focus with
  | toffoli =>
      refine (NativeResources.bound_le_allowance physical kind .toffoli
        (eea_toffoli_le physical) (KernelNumbers.horner_toffoli physical.odd)).trans ?_
      simp only [NativeResources.gateAllowance, gateBound, PreciseNativeCounts.maskBound,
        PreciseNativeCounts.resetBound, PreciseNativeCounts.swapBound, reduceCtorEq,
        ite_false, ite_true]
      omega
  | cnot =>
      refine (NativeResources.bound_le_allowance physical kind .cnot
        (eea_cnot_le physical) (KernelNumbers.horner_cnot physical.odd)).trans ?_
      simp only [NativeResources.gateAllowance, gateBound, PreciseNativeCounts.maskBound,
        PreciseNativeCounts.resetBound, PreciseNativeCounts.swapBound, reduceCtorEq,
        ite_false, ite_true]
      omega
  | singleQubit =>
      refine (NativeResources.bound_le_allowance physical kind .singleQubit
        ((eea_single physical).le) (KernelNumbers.horner_single physical.odd)).trans ?_
      simp only [NativeResources.gateAllowance, gateBound, PreciseNativeCounts.maskBound,
        PreciseNativeCounts.resetBound, PreciseNativeCounts.swapBound, reduceCtorEq,
        ite_false, ite_true]
      omega

lemma code_gate_count_le (kind : Kind) (coordinate : AlgorithmGate.Coordinate)
    (path : (physical.code (services := services) kind).Path) :
    ResourcePool.count (model := Control.model services) (.gate coordinate)
      ((physical.code (services := services) kind).resourcePool path) ≤
      gateBound kind coordinate physical.width :=
  (NativeResources.code_count_le physical kind coordinate path).trans
    (callGateEnvelope_le physical kind coordinate)

/-- The complete original reset and paid mask are included before this fixed duration bound. -/
def timeBound (kind : Kind) (width : Nat) : Nat :=
  822779691 + 4 * Control.PreciseResources.transferTime
    (if kind = .division then .temporary else .normal) width

/-- The actual call's symbolic duration fits the fixed P-256 number at its control width. -/
lemma callTimeEnvelope_le (kind : Kind) :
    NativeResources.timeBound physical kind ≤ timeBound kind physical.width := by
  refine (NativeResources.timeBound_le_allowance physical kind (eea_time_le physical)
    (KernelNumbers.horner_time physical.odd)).trans ?_
  unfold NativeResources.timeAllowance timeBound
  omega

lemma code_time_le (kind : Kind) (path : (physical.code (services := services) kind).Path) :
    (physical.code (services := services) kind).quantumTime path ≤ timeBound kind physical.width :=
  (NativeResources.code_time_le physical kind path).trans (callTimeEnvelope_le physical kind)

end
end CallNumbers
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.SparseInstance
