/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Stored
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Stored.Correction.Resources

/-!
# The same paid stored-mask schedule on the complete actual Window ambient

The native compute, full target and saved words, and physical control have
already been placed on the complete bank. Only then is the one existing
StoredCorrection.code instantiated directly in its actual full context. No
allowAllocation=true Frame circuit is embedded as an allocation-free child.
The supplied bank, address and selector deficit must be prepared and paid by
the enclosing caller. Runtime backend workspace is not hidden in Reference.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Phase.Stored

namespace Window

noncomputable section

open QuantumAlg Execution EncodedBit EncodedBit.WindowLookup
open Point.Call.Phase.Window

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (bit : EncodedBit (Frame.encoding capacity))
  (outside : bit.wire ∉ Set.range (Placement.subsystem within Sparse.ports).wires)
  (separate : ∀ index : Fin capacity, bit.wire ≠ (Frame.work1Bit capacity index).wire)
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (sameWires : (QubitLayout.canonical (Point.Window.encoding capacity).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (mask : CInputRef ctx (.bits capacity)) (scratch : CWriteRef ctx .bit)

/-- Existing paid code is constructed directly on the genuine full Window physical interface. -/
def code : Circuit (StoredBits.model services) ctx ctx :=
  MeasuredUncompute.StoredCorrection.code (QubitLayout.canonical _) sameWires
    (compute params within odd bit outside) (word capacity .numerator) (control bit)
    (word capacity .work1) (control_word_ne bit separate) mask scratch

/-- The same actual Store update and both ordered feedback paths remain recorded. -/
def record (store : Store ctx) : Store ctx ×
    (code (services := services) params within odd bit outside separate sameWires
      mask scratch).Path :=
  MeasuredUncompute.StoredCorrection.record (QubitLayout.canonical _) sameWires
    (compute params within odd bit outside) (word capacity .numerator) (control bit)
    (word capacity .work1) (control_word_ne bit separate) mask scratch store

/-- Reading the nominal full mask only normalizes its interpretation; native syntax stays fixed. -/
lemma branch_program (value : CShape.Value (.bits capacity)) :
    (MeasuredUncompute.Recompute.program (QubitLayout.canonical _)
      (compute params within odd bit outside) (word capacity .numerator)
      (fun index => (value.bitGet index).toBool)).seq
        (Word.PhaseCorrection.Controlled.program (QubitLayout.canonical _) .empty (control bit)
          (word capacity .work1) (control_word_ne bit separate) false
          (fun index => (value.bitGet index).toBool)) =
      program params within odd bit outside separate (resultConstant value) := by
  rw [Point.Call.Phase.Stored.mask_functions]
  rfl

/-- Actual full-CQ execution keeps all bank/Reference correlations and original chronological
history. -/
lemma code_execute (disjoint : scratch.key ∉ mask.storageKeys)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (code params within odd bit outside separate sameWires mask scratch).execute
      environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((StoredPhase.nativeAt (QubitLayout.canonical _) sameWires
          (program params within odd bit outside separate
            (resultConstant (entry.1.read mask)))).matrix environment.quantum)
              (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
                let result := record params within odd bit outside separate sameWires
                  mask scratch entry.1
                (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  let firstOps : (Store ctx × (services.HiddenState × History)) →
      UnitaryOperator (ctx.register.prod Reference) := fun entry =>
    UnitaryOperator.prodTensor
      ((StoredPhase.nativeAt (QubitLayout.canonical _) sameWires
        ((MeasuredUncompute.Recompute.program (QubitLayout.canonical _)
          (compute params within odd bit outside) (word capacity .numerator)
          (fun index => ((entry.1.read mask).bitGet index).toBool)).seq
            (Word.PhaseCorrection.Controlled.program (QubitLayout.canonical _) .empty
              (control bit) (word capacity .work1) (control_word_ne bit separate) false
              (fun index => ((entry.1.read mask).bitGet index).toBool)))).matrix
                environment.quantum) (1 : UnitaryOperator Reference)
  let secondOps : (Store ctx × (services.HiddenState × History)) →
      UnitaryOperator (ctx.register.prod Reference) := fun entry =>
    UnitaryOperator.prodTensor
      ((StoredPhase.nativeAt (QubitLayout.canonical _) sameWires
        (program params within odd bit outside separate
          (resultConstant (entry.1.read mask)))).matrix environment.quantum)
            (1 : UnitaryOperator Reference)
  have operators : firstOps = secondOps := by
    funext entry
    exact congrArg (fun body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Point.Window.encoding capacity).width).toQuantum =>
        UnitaryOperator.prodTensor
          ((StoredPhase.nativeAt (QubitLayout.canonical _) sameWires body).matrix
            environment.quantum) (1 : UnitaryOperator Reference))
      (branch_program params within odd bit outside separate (entry.1.read mask))
  let update : (Store ctx × (services.HiddenState × History)) →
      Store ctx × (services.HiddenState × (History ×
        (code (services := services) params within odd bit outside separate
          sameWires mask scratch).Path)) := fun entry =>
    let result := record (services := services) params within odd bit outside separate
      sameWires mask scratch entry.1
    (result.1, (entry.2.1, (entry.2.2, result.2)))
  have records : (fun entry : Store ctx × (services.HiddenState × History) =>
      let result := MeasuredUncompute.StoredCorrection.record (services := services)
        (QubitLayout.canonical _) sameWires (compute params within odd bit outside)
        (word capacity .numerator) (control bit) (word capacity .work1)
        (control_word_ne bit separate) mask scratch entry.1
      (result.1, (entry.2.1, (entry.2.2, result.2)))) = update := rfl
  have actual := MeasuredUncompute.StoredCorrection.code_execute
    (QubitLayout.canonical _) sameWires (compute params within odd bit outside)
    (word capacity .numerator) (control bit) (word capacity .work1)
    (control_word_ne bit separate) mask scratch disjoint environment Reference state
  change _ = (state.applyUnitary firstOps).mapClassical _ at actual
  rw [operators, records] at actual
  change _ = (state.applyUnitary secondOps).mapClassical update
  unfold code
  refine actual.trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Every original structural classical read outside the real scratch is retained. -/
lemma record_other (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (disjoint : scratch.key ∉ observed.storageKeys) :
    (record (services := services) params within odd bit outside separate sameWires
      mask scratch store).1.read observed = store.read observed :=
  MeasuredUncompute.StoredCorrection.record_other (QubitLayout.canonical _) sameWires
    (compute params within odd bit outside) (word capacity .numerator) (control bit)
    (word capacity .work1) (control_word_ne bit separate) mask scratch store observed disjoint

/-- Both real schedules consume the same original phase-entry full-C mask, including high bits. -/
lemma record_mask (store : Store ctx) (disjoint : scratch.key ∉ mask.storageKeys) :
    (record (services := services) params within odd bit outside separate sameWires
      mask scratch store).1.read mask = store.read mask :=
  record_other params within odd bit outside separate sameWires mask scratch store mask disjoint

/-- The actual scratch clears are represented in both the recorded Store and the paid schedule. -/
lemma record_scratch_zero (store : Store ctx) :
    ((record (services := services) params within odd bit outside separate sameWires
      mask scratch store).1.read (.storage scratch.toCStorageRef)).toBool = false :=
  MeasuredUncompute.StoredCorrection.record_scratch_zero (QubitLayout.canonical _) sameWires
    (compute params within odd bit outside) (word capacity .numerator) (control bit)
    (word capacity .work1) (control_word_ne bit separate) mask scratch store

/-- Every path pays both native parts and both actual complete-mask feedback schedules. -/
lemma code_resourcePool
    (path : (code (services := services) params within odd bit outside separate
      sameWires mask scratch).Path) :
    (code params within odd bit outside separate sameWires mask scratch).resourcePool path =
      (StoredPhase.nativeAt (QubitLayout.canonical _) sameWires
        (compute params within odd bit outside)).eventCost BitWord.model services +
      ((StoredPhase.code (QubitLayout.canonical _) sameWires (word capacity .numerator)
        mask scratch).resourcePool path.1.2.1 +
        (StoredPhase.nativeAt (QubitLayout.canonical _) sameWires
          ((compute params within odd bit outside).dagger
            (AlgorithmGate.oracleFreeAdjoints .empty))).eventCost BitWord.model services) +
      (MeasuredUncompute.StoredControlledPhase.code (QubitLayout.canonical _) sameWires
        (control bit) (word capacity .work1) (control_word_ne bit separate)
        mask scratch).resourcePool path.2 := by
  unfold code MeasuredUncompute.StoredCorrection.code MeasuredUncompute.StoredRecompute.code
    MeasuredUncompute.StoredRecompute.tailCode MeasuredUncompute.StoredRecompute.nativeCode
    at path ⊢
  simp only [Circuit.resourcePool, Circuit.eventTrace, ResourcePool.ofList_append,
    UnitaryCircuit.ofList_eventTrace_eq_eventCost]

/-- Complete-mask copies and both pairs of real clears stay paid in the full ambient. -/
lemma code_classical_weight
    (path : (code (services := services) params within odd bit outside separate
      sameWires mask scratch).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code params within odd bit outside separate sameWires mask scratch).resourcePool path) =
        2 * (capacity + 2) :=
  MeasuredUncompute.StoredCorrection.code_classical_weight (QubitLayout.canonical _) sameWires
    (compute params within odd bit outside) (word capacity .numerator) (control bit)
    (word capacity .work1) (control_word_ne bit separate) mask scratch path

end

end Window

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Phase.Stored
