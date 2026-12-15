/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Boundary
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Accounting
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder.Coordinates
import all QuantumAlg.Core.Execution.Measurement.Cells
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame.Coordinates

/-! # The original classical verification and retained output don't emit quantum events -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost

open QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Boundary
open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Query.Sparse.Source
open Arithmetic.Point.Window.Sampling (VerificationPorts)
open Arithmetic.Point.Window.Sampling.Recovery

noncomputable section

lemma retained_allocation_no_nonclassical {ctx : RuntimeCtx .quantum}
    (services : ClassicalOracleModel) (dimension : ℕ+) (count : Nat) :
    NoNonclassicalEvents (MeasurementCells.allocate (model := StoredWordInput.model services)
      ctx dimension count) := by
  intro event _ path
  change ResourcePool.count event (ResourcePool.ofList
    ((MeasurementCells.allocate (model := StoredWordInput.model services)
      ctx dimension count).eventTrace path)) = 0
  rw [MeasurementCells.allocate_eventTrace, ResourcePool.ofList_nil, ResourcePool.count_zero]

lemma first_verifier_no_nonclassical (base : RuntimeCtx .quantum)
    (w s : Nat) (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape w s)) :
    NoNonclassicalEvents (scopedFirstVerifier base w s empty services input) :=
  Arithmetic.Point.Window.Sampling.retained_verifier_count_zero services
    (originalRetainedRead base w s empty input) (roundResults base w s empty)

lemma later_verifier_no_nonclassical (base : RuntimeCtx .quantum)
    (capacity scalarWidth : Nat) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (input : CInputRef base (Input.shape capacity scalarWidth)) :
    NoNonclassicalEvents (retryVerify base capacity scalarWidth empty services input) := by
  intro event outside path
  unfold retryVerify
  exact CandidateCheck.Native.Nearest.stored_checker_count_zero event outside _ _ _ _ _ _ _ path

lemma checked_pack_no_nonclassical {ctx : RuntimeCtx .quantum} {width scalarWidth : Nat}
    (services : ClassicalOracleModel) (ports : VerificationPorts ctx width scalarWidth) :
    NoNonclassicalEvents (packCheckedOutput services ports) := by
  intro event outside path
  obtain ⟨coordinate, trace⟩ := pack_checked_trace services ports path
  change ResourcePool.count event (ResourcePool.ofList
    ((packCheckedOutput services ports).eventTrace path)) = 0
  rw [trace]
  exact ResourcePool.count_singleton_of_ne (outside coordinate) 1

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost
