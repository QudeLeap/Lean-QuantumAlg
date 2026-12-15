/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Sparse
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Stored.Correction.Resources
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Stored.Controlled.Resources
import all QuantumAlg.Components.Encoded.Circuit.Stored.Phase
import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits.Resources
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Circuit

/-!
# The existing paid full-mask correction instantiated with fixed sparse point compute

The actual code is the existing StoredCorrection schedule with the original
full-Y/full-A words and one fixed physical sparse compute. Native branch operators
use resultConstant only to interpret the already read mask. Both actual paths,
original History, incoming phase-entry mask, scratch clear and Reference remain.
This Frame-only code has allowAllocation=true. It cannot be directly embedded as
an allocation-free Circuit child in a larger Window or runtime bank: the fixed
native compute, words and control must first have their actual ambient placement,
then the same generic StoredCorrection code is instantiated on that full ambient.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Phase.Stored

noncomputable section

open QuantumAlg Execution EncodedBit EncodedBit.WindowLookup

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (control : EncodedBit (Frame.encoding capacity))
  (outside : control.wire ∉ Set.range (Placement.subsystem within Sparse.ports).wires)
  (different : ∀ index : Fin capacity,
    control.wire ≠ (Frame.work1Bit capacity index).wire)
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (sameWires : (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (mask : CInputRef ctx (.bits capacity)) (scratch : CWriteRef ctx .bit)

/-- The same fixed actual compute and both complete original physical words supply the paid code. -/
def code : Circuit (StoredBits.model services) ctx ctx :=
  MeasuredUncompute.StoredCorrection.code (QubitLayout.canonical _) sameWires
    (Sparse.compute params within odd control outside) (Sparse.word capacity .numerator)
    control (Sparse.word capacity .work1) different mask scratch

/-- Both actual chronological feedback paths and the genuine intermediate Store remain recorded. -/
def record (store : Store ctx) : Store ctx ×
    (code (services := services) params within odd control outside different
      sameWires mask scratch).Path :=
  MeasuredUncompute.StoredCorrection.record (QubitLayout.canonical _) sameWires
    (Sparse.compute params within odd control outside) (Sparse.word capacity .numerator)
    control (Sparse.word capacity .work1) different mask scratch store

/-- The actual nominal stored bit and the numerical interpretation have the same readout. -/
lemma mask_functions (value : CShape.Value (.bits capacity)) :
    (fun index => (value.bitGet index).toBool) =
      (fun index : Fin capacity => (resultConstant value).val.testBit index.val) := by
  funext index
  exact (resultConstant_testBit value index).symm

/-- Interpreting the already read full mask changes no fixed native arm or instruction order. -/
lemma branch_program (value : CShape.Value (.bits capacity)) :
    (MeasuredUncompute.Recompute.program (QubitLayout.canonical _)
      (Sparse.compute params within odd control outside) (Sparse.word capacity .numerator)
      (fun index => (value.bitGet index).toBool)).seq
        (Word.PhaseCorrection.Controlled.program (QubitLayout.canonical _) .empty control
          (Sparse.word capacity .work1) different false
          (fun index => (value.bitGet index).toBool)) =
      Sparse.program params within odd control outside different (resultConstant value) := by
  rw [mask_functions]
  rfl

/-- Complete actual CQ execution uses the same original phase-entry full mask in both sectors. -/
lemma code_execute (separate : scratch.key ∉ mask.storageKeys)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (code params within odd control outside different sameWires mask scratch).execute
      environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((StoredPhase.nativeAt (QubitLayout.canonical _) sameWires
          (Sparse.program params within odd control outside different
            (resultConstant (entry.1.read mask)))).matrix environment.quantum)
              (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
                let result := record params within odd control outside different
                  sameWires mask scratch entry.1
                (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  have actual := MeasuredUncompute.StoredCorrection.code_execute
    (QubitLayout.canonical _) sameWires (Sparse.compute params within odd control outside)
    (Sparse.word capacity .numerator) control (Sparse.word capacity .work1) different
    mask scratch separate environment Reference state
  simp only [branch_program] at actual
  unfold code record
  refine actual.trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Every original structural Store reference outside the real scratch is preserved. -/
lemma record_other (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (separate : scratch.key ∉ observed.storageKeys) :
    (record (services := services) params within odd control outside different
      sameWires mask scratch store).1.read observed = store.read observed :=
  MeasuredUncompute.StoredCorrection.record_other (QubitLayout.canonical _) sameWires
    (Sparse.compute params within odd control outside) (Sparse.word capacity .numerator)
    control (Sparse.word capacity .work1) different mask scratch store observed separate

/-- The complete incoming phase mask survives both paid schedules, including all high bits. -/
lemma record_mask (store : Store ctx) (separate : scratch.key ∉ mask.storageKeys) :
    (record (services := services) params within odd control outside different
      sameWires mask scratch store).1.read mask = store.read mask :=
  record_other params within odd control outside different sameWires mask scratch
    store mask separate

/-- The real shared scratch is zero after the actual second cleanup. -/
lemma record_scratch_zero (store : Store ctx) :
    ((record (services := services) params within odd control outside different
      sameWires mask scratch store).1.read (.storage scratch.toCStorageRef)).toBool = false :=
  MeasuredUncompute.StoredCorrection.record_scratch_zero (QubitLayout.canonical _) sameWires
    (Sparse.compute params within odd control outside) (Sparse.word capacity .numerator)
    control (Sparse.word capacity .work1) different mask scratch store

/-- Resources retain both actual schedules beside the actual fixed compute and literal dagger. -/
lemma code_resourcePool
    (path : (code (services := services) params within odd control outside different
      sameWires mask scratch).Path) :
    (code params within odd control outside different sameWires mask scratch).resourcePool path =
      (StoredPhase.nativeAt (QubitLayout.canonical _) sameWires
        (Sparse.compute params within odd control outside)).eventCost BitWord.model services +
      ((StoredPhase.code (QubitLayout.canonical _) sameWires (Sparse.word capacity .numerator)
        mask scratch).resourcePool path.1.2.1 +
        (StoredPhase.nativeAt (QubitLayout.canonical _) sameWires
          ((Sparse.compute params within odd control outside).dagger
            (AlgorithmGate.oracleFreeAdjoints .empty))).eventCost BitWord.model services) +
      (MeasuredUncompute.StoredControlledPhase.code (QubitLayout.canonical _) sameWires control
        (Sparse.word capacity .work1) different mask scratch).resourcePool path.2 := by
  unfold code MeasuredUncompute.StoredCorrection.code MeasuredUncompute.StoredRecompute.code
    MeasuredUncompute.StoredRecompute.tailCode MeasuredUncompute.StoredRecompute.nativeCode
    at path ⊢
  simp only [Circuit.resourcePool, Circuit.eventTrace, ResourcePool.ofList_append,
    UnitaryCircuit.ofList_eventTrace_eq_eventCost]

/-- Full-mask reads and clears are paid twice, independently of the native semantic equality. -/
lemma code_classical_weight
    (path : (code (services := services) params within odd control outside different
      sameWires mask scratch).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code params within odd control outside different sameWires mask scratch).resourcePool
        path) = 2 * (capacity + 2) :=
  MeasuredUncompute.StoredCorrection.code_classical_weight (QubitLayout.canonical _) sameWires
    (Sparse.compute params within odd control outside) (Sparse.word capacity .numerator)
    control (Sparse.word capacity .work1) different mask scratch path

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Phase.Stored
