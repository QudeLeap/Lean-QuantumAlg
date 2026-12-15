/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Loader
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder.Events
import all QuantumAlg.Core.Execution.Measurement.Cells
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.ResetMeasurementCount
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame.Coordinates
import all QuantumAlg.Components.GateModel.Algorithm.Resources.NonGate

/-! # Coordinatewise loader, retained results, verifier and checked output bounds -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Factory Sampling Sampling.Recovery QuantumFourierTransform.Semiclassical.Window
open CandidateCheck.Native.Nearest (stored_checker_pool_le storedCheckerEnvelope)
open AlgorithmGate (NonGateBound)

private lemma loader_selected_le {services : ClassicalOracleModel}
    (copies selected : Nat) (bounded : selected ≤ copies) :
    loaderEventPool services copies selected ≤ loaderEventPool services copies copies := by
  apply ResourcePool.le_iff_count.mpr
  intro event
  simp only [loaderEventPool, ResourcePool.count_add, ResourcePool.count_nsmul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ bounded) _

private def prepareLoadPool (width : Nat) : ResourcePool (StoredWordInput.model .empty) :=
  ResourcePool.scale (Arithmetic.Point.Window.encoding width).width
      (ResourcePool.singleton (model := StoredWordInput.model .empty) (.preparation (2 : ℕ+))) +
    loaderEventPool .empty (width + width) (width + width)

private lemma prepare_load_bound (base : RuntimeCtx .quantum)
    (width scalarWidth baseCount : Nat) (empty : base.quantumWires = []) :
    NonGateBound (Arithmetic.Point.Window.Factory.Prepared.prepareAndLoad base width scalarWidth
      baseCount empty .empty) (prepareLoadPool width) := by
  apply NonGateBound.of_pool
  intro path
  obtain ⟨selected, bounded, pool⟩ := Arithmetic.Point.Window.Factory.Prepared.loader_resourcePool
    base width scalarWidth baseCount empty .empty path.2
  unfold Circuit.resourcePool
  rw [Arithmetic.Point.Window.Factory.Prepared.prepareAndLoad_events, ResourcePool.ofList_append,
    ResourcePool.ofList_replicate]
  exact ResourcePool.add_mono le_rfl (pool.trans_le (loader_selected_le _ selected bounded))

private lemma cell_bound {ctx : RuntimeCtx .quantum} (dimension : ℕ+) (count : Nat) :
    NonGateBound (MeasurementCells.allocate (model := StoredWordInput.model .empty)
      ctx dimension count) 0 := by
  apply NonGateBound.of_pool
  intro path
  rw [Circuit.resourcePool, MeasurementCells.allocate_eventTrace, ResourcePool.ofList_nil]

private def checkedOutputPool (width : Nat) : ResourcePool (StoredWordInput.model .empty) :=
  ResourcePool.ofList [.classicalOperation (BitWord.selectedCoordinate
    (execution := StoredWordInput.model .empty) (.nominalEncoding (.packOption width)))]

private lemma checked_output_bound {ctx : RuntimeCtx .quantum} {width scalar : Nat}
    (ports : Arithmetic.Point.Window.Sampling.VerificationPorts ctx width scalar) :
    NonGateBound (packCheckedOutput .empty ports) (checkedOutputPool (scalar + 4)) := by
  apply NonGateBound.of_pool
  intro path
  unfold packCheckedOutput at path ⊢
  dsimp only [Circuit.resourcePool, retainRetryOutput, Circuit.eventTrace, List.nil_append]
  rw [BitWord.bitWord_instruction_eventTrace]
  exact le_rfl

private def checkerPool (width scalar : Nat) :=
  storedCheckerEnvelope (StoredWordInput.model .empty) width scalar

private lemma first_checker_bound {ctx : RuntimeCtx .quantum} {width scalar : Nat}
    (input : CInputRef ctx (Input.shape width scalar))
    (results : BitPosition (scalar + 4) → CWriteRef ctx (.finite 2)) :
    NonGateBound (verifyRetainedOutcomes .empty input results) (checkerPool width scalar) := by
  let reserve := verificationAllocation (ctx := ctx) (w := width) (scalarWidth := scalar) .empty
  let verify := completeVerification .empty input results
  have first : NonGateBound reserve 0 :=
    NonGateBound.of_pool (fun path => (verification_alloc_pool_empty .empty path).le)
  have last : NonGateBound verify (checkerPool width scalar) :=
    NonGateBound.of_pool (fun path => stored_checker_pool_le _ _ _ _ _ _ _ path)
  exact first.after_zero last

private lemma later_checker_bound (base : RuntimeCtx .quantum) {width scalar : Nat}
    (empty : base.quantumWires = []) (input : CInputRef base (Input.shape width scalar)) :
    NonGateBound (retryVerify base width scalar empty .empty input) (checkerPool width scalar) := by
  unfold retryVerify
  exact NonGateBound.of_pool (fun path => stored_checker_pool_le _ _ _ _ _ _ _ path)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
