/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Original.Execution
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Original.Readout
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Reusable.Reference
import all QuantumAlg.Core.Execution.Basis.Seeded
import all QuantumAlg.Core.Execution.MarginalLaws
import all QuantumAlg.Primitives.ZReset.Frame

/-! # Exact Born probability of one actual paid round in every retained reference fiber -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data
local instance (p : Prop) : Decidable p := Classical.propDecidable p

universe u

variable {G : Type u} [Group G] [Fintype G] {ctx : RuntimeCtx .quantum}
    (source : KnownOrderProblem G)

local notation "geom" => Geometry.ofProblem source
local notation "m" => Geometry.model geom G
local notation "width" => (OrderPreparation.width source + OrderPreparation.width source)
local notation "expansion" => OrderExecution.canonicalExpansion source

omit [Fintype G] in
private lemma originalNative_zero_image
    (layout : (geom).layout.wires = ctx.quantumLayout.wires)
    (basis : ctx.quantumLayout.Basis) :
    originalNativeOperator source layout basis ctx.quantumLayout.zeroLabel =
      Binary.Fourier.evolvedState source expansion
        ((basisOfEqualWires (geom).layout ctx.quantumLayout layout).symm basis) := by
  let coordinates := basisOfEqualWires (geom).layout ctx.quantumLayout layout
  have zero : coordinates (geom).layout.zeroLabel = ctx.quantumLayout.zeroLabel := by
    funext destination
    obtain ⟨position, rfl⟩ := (positionsOfEqualWires (geom).layout ctx.quantumLayout
      layout).surjective destination
    apply Fin.ext
    exact basisOfEqualWires_value (geom).layout ctx.quantumLayout layout
      (geom).layout.zeroLabel position
  have opposite := (congrArg coordinates.symm zero).symm.trans
    (coordinates.symm_apply_apply (geom).layout.zeroLabel)
  let originalLayout := Binary.Oracle.layout source
  let originalWires : originalLayout.wires = ctx.quantumLayout.wires := layout
  let code := Binary.Circuit.circuit source expansion
  let oracle := Binary.Oracle.interpretation source
  have operator := unitaryOfEqualWires_matrix originalLayout ctx.quantumLayout originalWires
    oracle code
  have entry := congrArg (fun (linear : UnitaryOperator ctx.register) =>
    linear basis ctx.quantumLayout.zeroLabel) operator
  refine entry.trans ?_
  change ((Binary.Circuit.circuit source expansion).matrix
    (Binary.Oracle.interpretation source)) (coordinates.symm basis)
      (coordinates.symm ctx.quantumLayout.zeroLabel) = _
  have placed : coordinates.symm ctx.quantumLayout.zeroLabel =
      (Binary.Oracle.layout source).zeroLabel := opposite
  refine (congrArg (fun column : (Binary.Oracle.layout source).Basis =>
    (code.matrix oracle) (coordinates.symm basis) column) placed).trans ?_
  exact (HilbertOperator.applyVec_ket
    (((Binary.Circuit.circuit source expansion).matrix (Binary.Oracle.interpretation source)) :
      HilbertOperator (Binary.Oracle.layout source).register)
    (Binary.Oracle.layout source).zeroLabel (coordinates.symm basis)).symm

omit [Fintype G] in
private lemma originalNative_output_mass
    (layout : (geom).layout.wires = ctx.quantumLayout.wires)
    (outcome : TerminalZMeasure.Outcome width) :
    (∑ basis : ctx.register.Index,
      if Binary.readout source ((basisOfEqualWires (geom).layout ctx.quantumLayout layout).symm
          basis) = outcome then
        ‖originalNativeOperator source layout basis ctx.quantumLayout.zeroLabel‖ ^ 2 else 0) =
      (Binary.outcomePMF source expansion outcome).toReal := by
  simp_rw [originalNative_zero_image source layout]
  let coordinates := basisOfEqualWires (geom).layout ctx.quantumLayout layout
  let mass (basis : (Binary.Oracle.layout source).Basis) :
      ℝ := ‖Binary.Fourier.evolvedState source expansion basis‖ ^ 2
  refine (coordinates.symm.sum_comp (fun basis : (Binary.Oracle.layout source).Basis =>
    if Binary.readout source basis = outcome then mass basis else 0)).trans ?_
  change (∑ basis : (Binary.Oracle.layout source).Basis,
    if Binary.readout source basis = outcome then mass basis else 0) =
    (Binary.outcomePMF source expansion outcome).toReal
  rw [Binary.outcomePMF, PMF.map_apply, tsum_fintype]
  simp only [Binary.basisPMF, PMF.ofFintype_apply]
  rw [ENNReal.toReal_sum]
  swap
  · intro basis _
    split <;> simp
  apply Finset.sum_congr rfl
  intro basis _
  by_cases same : Binary.readout source basis = outcome
  · simp only [same, ite_true, mass, ENNReal.toReal_ofReal (sq_nonneg _)]
  · simp only [same, Ne.symm same, ite_false, ENNReal.toReal_zero]

private lemma local_readout_weight
    (layout : (geom).layout.wires = ctx.quantumLayout.wires)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((m).HiddenState × History))
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state)
    (weight : Store ctx → ℂ) (outcome : TerminalZMeasure.Outcome width)
    (left right : Reference.Index) :
    let operator := originalNativeOperator source layout
    let acted := state.applyUnitary (fun _ =>
      UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference))
    let decode := fun basis => Binary.readout source
      ((basisOfEqualWires (geom).layout ctx.quantumLayout layout).symm basis)
    ExecutionState.referenceFiberSum acted
      (fun row basis => weight row.1 * (if decode basis = outcome then 1 else 0)) left right =
      ExecutionState.referenceFiberSum state
        (fun row _ => weight row.1 *
          ((Binary.outcomePMF source expansion outcome).toReal : ℂ)) left right := by
  let operator := originalNativeOperator source layout
  let joint := UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference)
  let acted := state.applyUnitary (fun _ => joint)
  let decode := fun basis => Binary.readout source
    ((basisOfEqualWires (geom).layout ctx.quantumLayout layout).symm basis)
  let W (store : Store ctx) (basis : ctx.register.Index) :=
    weight store * (if decode basis = outcome then (1 : ℂ) else 0)
  let factor := (Binary.outcomePMF source expansion outcome).toReal
  have blocks := BasisSeeded.fiber_store_blocks (ctx := ctx) acted W left right
  have initial := BasisSeeded.referenceFiberSum_seed ctx.quantumLayout.zeroLabel state seeded
    (fun store => weight store * (factor : ℂ)) left right
  refine blocks.trans (Eq.trans ?_ initial.symm)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro store _
  let seed := ctx.quantumLayout.zeroLabel
  let coefficient := (state.filterClassical (fun row => row.1 = store)).quantumMarginal.matrix
    (seed, left) (seed, right)
  have entry (basis : ctx.register.Index) :
      (acted.filterClassical (fun row => row.1 = store)).quantumMarginal.matrix
        (basis, left) (basis, right) =
      operator basis seed * coefficient * star (operator basis seed) := by
    unfold acted
    rw [ZReset.filter_applyUnitary, ExecutionState.fixedUnitary_quantumMarginal]
    exact BasisSeeded.unitary_entry seed state seeded operator store basis basis left right
  simp only [entry, Reusable.source_weight]
  have term (basis : ctx.register.Index) :
      W store basis * (((‖operator basis seed‖ ^ 2 : ℝ) : ℂ) * coefficient) =
        weight store * ((((if decode basis = outcome then
          ‖operator basis seed‖ ^ 2 else 0 : ℝ) : ℂ)) * coefficient) := by
    unfold W
    by_cases same : decode basis = outcome
    · simp only [ite_eq_left same, mul_one]
    · simp only [ite_eq_right same, Complex.ofReal_zero, zero_mul, mul_zero]
  simp only [term, ← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
  rw [originalNative_output_mass source layout]
  exact (mul_assoc _ _ _).symm

/-- Each actual active round adds exactly one independent source Born factor and retains every
early read through the same genuine source operator, measurement, and physical reset. -/
lemma round_original_weighted_born
    (layout : (geom).layout.wires = ctx.quantumLayout.wires)
    (prepare : Circuit m ctx ctx)
    (order : CInputRef ctx (.unsignedWord ((geom).orderWidth + 1)))
    (fits : (geom).orderWidth + 1 ≤ (geom).phaseWidth)
    (within : source.order < 2 ^ ((geom).orderWidth + 1))
    (path : Store ctx → prepare.Path)
    (prepared : Circuit.HasStoreUnitaryRecordOn
      (fun store => (store.read order).toNat = source.order) prepare
      (fun store => (store, path store)) (fun _ => sourcePreparation layout source.order_pos
        within fits (Binary.Oracle.interpretation source)) (sourceEnvironment (geom) source rfl))
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2)
    (scratch : CWriteRef ctx (.finite 2))
    (cells : Fin width → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective (fun index => (cells index).key))
    {shape : CShape} (earlier : CInputRef ctx shape) (weight : shape.Value → ℂ)
    (other : scratch.key ∉ (CInputRef.product earlier (nativeSample (geom) cells)).storageKeys)
    (preserved : ∀ store basis, (actualMeasuredStore (geometry := geom) (G := G)
      (List.ofFn (nativeReadout (geom) layout cells)) store basis).read earlier =
        store.read earlier)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((m).HiddenState × History))
    (live : ∀ row, 0 < (state.block row).mass → (row.1.read order).toNat = source.order)
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state)
    (outcome : TerminalZMeasure.Outcome width) (left right : Reference.Index) :
    let environment := sourceEnvironment (geom) source rfl
    let readouts : List (ZReadout ctx) := List.ofFn (nativeReadout (geom) layout cells)
    ExecutionState.referenceFiberSum
      ((roundWithPreparation prepare layout qubits readouts scratch).execute
        environment Reference state)
      (fun row _ => weight (row.1.read earlier) *
        (if Reusable.observedOutcome source (row.1.read (nativeSample (geom) cells)) = outcome then
          1 else 0)) left right =
    ExecutionState.referenceFiberSum state
      (fun row _ => weight (row.1.read earlier) *
        ((Binary.outcomePMF source expansion outcome).toReal : ℂ)) left right := by
  let environment := sourceEnvironment (geom) source rfl
  let readouts : List (ZReadout ctx) := List.ofFn (nativeReadout (geom) layout cells)
  let native : CInputRef ctx (.fixedVector width (.finite 2)) := nativeSample (geom) cells
  let read := CInputRef.product earlier native
  let decode (value : (CShape.product shape (.fixedVector width (.finite 2))).Value) :=
    weight value.first *
      (if Reusable.observedOutcome source value.second = outcome then (1 : ℂ) else 0)
  let header := prepare.seq (queryCode (G := G) layout)
  let fourier := fourierCode (G := G) layout
  let W (store : Store ctx) (basis : ctx.register.Index) :=
    decode ((actualMeasuredStore (geometry := geom) (G := G) readouts store basis).read read)
  have measured := round_actual_read_reference prepare layout qubits readouts scratch environment
    read other state decode left right
  refine measured.trans ?_
  have kept (store : Store ctx) (basis : ctx.register.Index) :
      W store basis = weight (store.read earlier) *
        (if Binary.readout source ((basisOfEqualWires (geom).layout ctx.quantumLayout
          layout).symm basis) = outcome then 1 else 0) := by
    unfold W decode read
    change weight ((actualMeasuredStore (geometry := geom) (G := G) readouts store basis).read
      earlier) * (if Reusable.observedOutcome source
        ((actualMeasuredStore (geometry := geom) (G := G) readouts store basis).read native) =
        outcome then 1 else 0) = _
    rw [preserved]
    have observed :
        Reusable.observedOutcome source
          ((actualMeasuredStore (geometry := geom) (G := G) readouts store basis).read native) =
        nativeMeasurementOutcome geom G layout cells store basis := by
      funext index
      unfold Reusable.observedOutcome nativeMeasurementOutcome readouts native
      rfl
    have equal := observed.trans (funext (paid_readout_original_at source layout cells distinct
      store basis))
    exact congrArg (fun seen : TerminalZMeasure.Outcome width =>
      weight (store.read earlier) * (if seen = outcome then 1 else 0)) equal
  have recorded := (native_header_original source prepare layout order fits within
    path prepared) Reference state live
  unfold Circuit.ExecutesStoreUnitaryRecord at recorded
  have grouped :
      ExecutionState.referenceFiberSum ((header.seq fourier).execute environment Reference state)
        (fun row basis => W row.1 basis) left right =
      ExecutionState.referenceFiberSum
        (fourier.execute environment Reference (header.execute environment Reference state))
        (fun row basis => W row.1 basis) left right := by
    rw [Circuit.execute_seq]
    unfold State.mapHistory
    exact ExecutionState.referenceFiberSum_mapClassical _ _ _ _ _
  refine grouped.symm.trans ?_
  rw [recorded, ExecutionState.referenceFiberSum_mapClassical]
  simp only [kept]
  exact local_readout_weight source layout state seeded (fun store => weight (store.read earlier))
    outcome left right

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
