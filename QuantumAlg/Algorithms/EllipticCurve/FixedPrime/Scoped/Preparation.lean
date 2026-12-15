/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum
import all QuantumAlg.Core.Execution.Trace.Preparation.Count
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Core.Base.Layout.Qubit.Quantum
import all QuantumAlg.Core.Execution.Trace.AuxiliaryResident
import all QuantumAlg.Core.Execution.Trace.WireRetention
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output

/-! # Preparation and dimension bounds from the retained bank layout -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open PrimeFieldShortWeierstrass.Arithmetic
open Point.Window
open Query.Sparse.Source Sampling Sampling.Recovery
open ClassicalWorkspace

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])

abbrev output :=
  retryOutputContext (RetryContext base w s empty) s

/-- Packing the scalar adds no wires to the live retry bank. -/
lemma output_wires :
    (Factory.Prepared.layout w).toQuantum.wires =
      (output base w s empty).quantumLayout.wires := by
  let current := RetryContext base w s empty
  have kept := RuntimeCtx.quantumWires_addRetained current current.canonicalFreshKey
    (retryOutputShape s) current.canonicalFreshKey_fresh
  exact (retryPhysicalWires base w s empty).trans
    (quantumLayout_wires_of_quantumWires kept).symm

lemma output_dimensions (dimension : ℕ+) {n : Nat} (width : (encoding w).width = n) :
    (output base w s empty).residentSpace (.quantumSystems dimension) =
      if (2 : ℕ+) = dimension then n else 0 := by
  rw [RuntimeCtx.residentSpace_quantumSystems, layout_dimensionCount_eq_count_wires]
  rw [← output_wires base w s empty, ← layout_dimensionCount_eq_count_wires]
  change QuantumLayout.dimensionCount
    (QubitLayout.canonical (encoding w).width).toQuantumLayout dimension = _
  rw [QubitLayout.toQuantumLayout_dimensionCount, width]

lemma quantum_peaks (services : ClassicalOracleModel) {a b : RuntimeCtx .quantum}
    (code : Circuit (StoredWordInput.model services) a b) (dimension : ℕ+) {n : Nat}
    (size : b.residentSpace (.quantumSystems dimension) = n) (path : code.Path) :
    code.peakResidentSpace path (.quantumSystems dimension) = n ∧
      code.peakAuxiliarySpace path (.quantumSystems dimension) ≤ n := by
  have resident := (Circuit.peakResidentQuantum_eq_output code path dimension).trans size
  exact ⟨resident, (Circuit.peakAuxiliarySpace_le_resident code path
    (.quantumSystems dimension)).trans_eq resident⟩

/-- Every positive run with this output prepares the bank once, independently of its retries. -/
lemma preparations (services : ClassicalOracleModel)
    (code : Circuit (StoredWordInput.model services) base (output base w s empty))
    {n : Nat} (width : (encoding w).width = n) :
    ∀ path : code.Path, (code.eventTrace path).countP Resource.Event.isPreparation = n := by
  intro path
  have initial : base.systemCount = 0 := by
    simp only [RuntimeCtx.systemCount, empty, List.length_nil]
  have final : (output base w s empty).systemCount = n := by
    have size := congrArg List.length (output_wires base w s empty)
    simpa only [Factory.Prepared.layout, QuantumLayout.wires_length, width] using size.symm
  have counted := Circuit.systemCount_eq_input_add_preparations code path
  rw [final, initial, Nat.zero_add] at counted
  exact counted.symm

lemma preparation_coordinate {services : ClassicalOracleModel}
    {before after : RuntimeCtx .quantum} {allowAllocation : Bool}
    (code : Circuit (StoredWordInput.model services) before after allowAllocation)
    (dimension : ℕ+) (limit : Nat)
    (counted : ∀ path : code.Path, (code.eventTrace path).countP Resource.Event.isPreparation =
      limit) :
    ∀ path : code.Path,
      ResourcePool.count (model := StoredWordInput.model services) (.preparation dimension)
        (code.resourcePool path) ≤ limit := by
  intro path
  rw [Circuit.resourcePool, ResourcePool.count_ofList, List.count_eq_countP]
  refine (List.countP_mono_left ?_).trans_eq (counted path)
  intro event _ selected
  have matching := beq_iff_eq.mp selected
  subst event
  rfl

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped
