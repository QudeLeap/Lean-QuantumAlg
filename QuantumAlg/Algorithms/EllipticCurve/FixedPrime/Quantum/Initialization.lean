/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Children
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Loader
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Accounting
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Resources.Classical
import all QuantumAlg.Core.Execution.Preparation.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Resources

/-! # Native gates, measurements and time of the real first initialization -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Factory

noncomputable section

lemma loader_pool_gate_bound (services : ClassicalOracleModel)
    (focus : AlgorithmGate.Coordinate) (copies selected : Nat) (bounded : selected ≤ copies) :
    ResourcePool.count (Resource.Event.gate (model := StoredWordInput.model services) focus)
      (loaderEventPool services copies selected) ≤ singleGateLimit copies focus := by
  cases focus <;> simp [loaderEventPool, loaderCopyEvent, loaderXEvent, singleGateLimit, bounded]

/-- A non-preparation event in the physical initializer can only come from its paid loader. -/
private lemma preparation_load_count (base : RuntimeCtx .quantum)
    (width scalarWidth baseCount : Nat) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (event : Resource.Event (StoredWordInput.model services))
    (noPreparation : event ≠ .preparation (2 : ℕ+))
    (path : (Prepared.prepareAndLoad base width scalarWidth baseCount empty services).Path) :
    ∃ selected ≤ width + width, ResourcePool.count event ((Prepared.prepareAndLoad base
      width scalarWidth baseCount empty services).resourcePool path) =
        ResourcePool.count event (loaderEventPool services (width + width) selected) := by
  let prepared := Resource.Event.preparation (model := StoredWordInput.model services) (2 : ℕ+)
  have noCharge : ResourcePool.count event (ResourcePool.ofList
      (List.replicate (Arithmetic.Point.Window.encoding width).width prepared)) = 0 := by
    rw [ResourcePool.ofList_replicate, ResourcePool.count_scale,
      ResourcePool.count_singleton_of_ne noPreparation, Nat.mul_zero]
  obtain ⟨selected, bounded, pool⟩ :=
    Prepared.loader_resourcePool base width scalarWidth baseCount empty services path.2
  refine ⟨selected, bounded, ?_⟩
  change ResourcePool.count event (ResourcePool.ofList
    ((Prepared.prepareAndLoad base width scalarWidth baseCount empty services).eventTrace path)) = _
  rw [Prepared.prepareAndLoad_events, ResourcePool.ofList_append, ResourcePool.count_add,
    noCharge, Nat.zero_add]
  exact congrArg (ResourcePool.count event) pool

lemma loader_pool_measurements (services : ClassicalOracleModel) (copies selected : Nat) :
    let event := Resource.Event.measurement (model := StoredWordInput.model services) (2 : ℕ+)
    ResourcePool.count event (loaderEventPool services copies selected) = 0 := by
  intro event
  have noCopy : event ≠ loaderCopyEvent services := fun impossible => nomatch impossible
  have noX : event ≠ loaderXEvent services := fun impossible => nomatch impossible
  simp only [loaderEventPool, ResourcePool.count_add, ResourcePool.count_nsmul,
    ResourcePool.count_singleton_of_ne noCopy, ResourcePool.count_singleton_of_ne noX,
    Nat.mul_zero, Nat.add_zero]

lemma preparation_load_gate_bound (base : RuntimeCtx .quantum)
    (width scalarWidth baseCount : Nat) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (focus : AlgorithmGate.Coordinate) :
    NativeGateBound focus (Prepared.prepareAndLoad base width scalarWidth baseCount empty services)
      (singleGateLimit (width + width) focus) := by
  intro path
  let event := Resource.Event.gate (model := StoredWordInput.model services) focus
  obtain ⟨selected, bounded, same⟩ := preparation_load_count base width scalarWidth baseCount
    empty services event (fun impossible => nomatch impossible) path
  exact same.trans_le (loader_pool_gate_bound services focus (width + width) selected bounded)

lemma preparation_load_time_bound (base : RuntimeCtx .quantum)
    (width scalarWidth baseCount : Nat) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) :
    NativeTimeBound (Prepared.prepareAndLoad base width scalarWidth baseCount empty services) 1 :=
  by
    intro path
    let entry := Prepared.classicalCtx base width scalarWidth baseCount
    let allocate : Circuit (StoredWordInput.model services) entry
        (Prepared.context base width scalarWidth baseCount empty) :=
      .prepareZero entry (Prepared.bankKey base width scalarWidth baseCount)
        (Prepared.layout width).toQuantum entry.canonicalFreshKey_fresh
        (Prepared.bank_disjoint base width scalarWidth baseCount empty)
    let load := Prepared.loader base width scalarWidth baseCount empty services
    have noTime : allocate.quantumTime path.1 = 0 :=
      Circuit.quantumTime_prepareZero entry (Prepared.bankKey base width scalarWidth baseCount)
        (Prepared.layout width).toQuantum entry.canonicalFreshKey_fresh
        (Prepared.bank_disjoint base width scalarWidth baseCount empty) path.1
    have serial := Circuit.quantumTime_seq allocate load path.1 path.2
    exact serial.trans_le ((congrArg (· + load.quantumTime path.2) noTime).trans_le
      (by simpa only [Nat.zero_add] using
        Prepared.loader_quantumTime_le base width scalarWidth baseCount empty services path.2))

lemma preparation_prefix_no_nonclassical (base : RuntimeCtx .quantum)
    (width scalarWidth baseCount : Nat) (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape width scalarWidth)) :
    NoNonclassicalEvents (SmallOrder.Preparation.code (model := StoredWordInput.model services)
      baseCount input) := by
  intro event nonclassical path
  exact SmallOrder.Preparation.code_count_zero (model := StoredWordInput.model services)
    (ctx := base) (width := width) (capacity := scalarWidth) baseCount input event nonclassical path

/-- Neither the small-order decision nor the physical bank and paid loader measure a qubit. -/
lemma actual_prepared_measurements (base : RuntimeCtx .quantum)
    (width scalarWidth baseCount : Nat) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (input : CInputRef base (Input.shape width scalarWidth)) :
    let code := Prepared.code base width scalarWidth baseCount empty services input
    let event := Resource.Event.measurement (model := StoredWordInput.model services) (2 : ℕ+)
    ∀ path : code.Path, ResourcePool.count event (code.resourcePool path) = 0 := by
  intro code event path
  let g5 := SmallOrder.Preparation.code (model := StoredWordInput.model services) baseCount input
  let load := Prepared.prepareAndLoad base width scalarWidth baseCount empty services
  have first := preparation_prefix_no_nonclassical base width scalarWidth baseCount services
    input event (fun _ impossible => nomatch impossible) path.1
  obtain ⟨selected, _, same⟩ := preparation_load_count base width scalarWidth baseCount
    empty services event (fun impossible => nomatch impossible) path.2
  have last := same.trans (loader_pool_measurements services (width + width) selected)
  exact (Circuit.resourcePool_count_seq g5 load event path).trans (congrArg₂ Nat.add first last)

lemma actual_prepared_gate_bound (base : RuntimeCtx .quantum)
    (width scalarWidth baseCount : Nat) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (input : CInputRef base (Input.shape width scalarWidth))
    (focus : AlgorithmGate.Coordinate) :
    NativeGateBound focus (Prepared.code base width scalarWidth baseCount empty services input)
      (singleGateLimit (width + width) focus) := by
  let g5 := SmallOrder.Preparation.code (model := StoredWordInput.model services)
    baseCount input
  let load := Prepared.prepareAndLoad base width scalarWidth baseCount empty services
  let zero := nonclassical_zero_gate g5
    (preparation_prefix_no_nonclassical base width scalarWidth baseCount services input) focus
  exact gate_bound_of_limit_eq (Nat.zero_add _) (gate_bound_seq focus g5 load zero
    (preparation_load_gate_bound base width scalarWidth baseCount empty services focus))

lemma actual_prepared_time_bound (base : RuntimeCtx .quantum)
    (width scalarWidth baseCount : Nat) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (input : CInputRef base (Input.shape width scalarWidth)) :
    NativeTimeBound (Prepared.code base width scalarWidth baseCount empty services input) 1 := by
  let g5 := SmallOrder.Preparation.code (model := StoredWordInput.model services)
    baseCount input
  let load := Prepared.prepareAndLoad base width scalarWidth baseCount empty services
  let noEvents := preparation_prefix_no_nonclassical base width scalarWidth baseCount services input
  let zero : NativeTimeBound g5 0 := fun path => (nonclassical_zero_time g5 noEvents path).le
  exact time_bound_of_limit_eq (Nat.zero_add _) (time_bound_seq g5 load zero
    (preparation_load_time_bound base width scalarWidth baseCount empty services))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost
