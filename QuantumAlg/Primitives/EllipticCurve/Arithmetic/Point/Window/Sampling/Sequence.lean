/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Index
import all QuantumAlg.Core.Execution.Instrument.Basic
import all QuantumAlg.Core.Execution.Instrument.Recorded.Vector
import QuantumAlg.Components.GateModel.Algorithm

/-! # Composition of actual recorded instruments in chronological window order -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

open Execution

noncomputable section

variable {totalBits : Nat} {ctx : RuntimeCtx .quantum} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel}

private abbrev WindowCircuit (ctx : RuntimeCtx .quantum) (operations : ClassicalOpModel)
    (services : ClassicalOracleModel) :=
  Circuit (.quantum AlgorithmGate.model .empty operations services) ctx ctx true

/-- Compose the supplied literal window code, using the actual terminal identity. -/
private def sequenceCode (window : WindowIndex totalBits → WindowCircuit ctx operations services) :
    List (WindowIndex totalBits) → WindowCircuit ctx operations services
  | [] => Circuit.id (model := .quantum AlgorithmGate.model .empty operations services)
      (allowAllocation := true) ctx
  | head :: rest => (window head).seq (sequenceCode window rest)

/-- Keep one outcome from each actual window in order and the final identity outcome. -/
private def SequenceOutcomes (outcome : WindowIndex totalBits → Type) :
    List (WindowIndex totalBits) → Type
  | [] => Unit
  | head :: rest => outcome head × SequenceOutcomes outcome rest

@[instance_reducible] private def sequenceOutcomesFintype (outcome : WindowIndex totalBits → Type)
    (finite : ∀ index, Fintype (outcome index)) :
    ∀ indices, Fintype (SequenceOutcomes outcome indices)
  | [] => inferInstanceAs (Fintype Unit)
  | head :: rest =>
      letI := finite head
      letI := sequenceOutcomesFintype outcome finite rest
      inferInstanceAs (Fintype (outcome head × SequenceOutcomes outcome rest))

private lemma reference_identity (Reference : Register) :
    Instrument.referenceLift Reference (1 : HilbertOperator ctx.register) = 1 := by
  ext row column
  rcases row with ⟨left, referenceLeft⟩
  rcases column with ⟨right, referenceRight⟩
  by_cases same : left = right <;> by_cases refSame : referenceLeft = referenceRight <;>
    simp [Instrument.referenceLift, Matrix.one_apply, Prod.mk.injEq, same, refSame]

/-- The chronological terminal identity appends only the literal Unit path. -/
private def terminalInstrument
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
      services).Environment) :
    Instrument (Circuit.id (model := .quantum AlgorithmGate.model .empty operations services)
      (allowAllocation := true) ctx) Unit environment where
  record store _ := (store, ())
  operator _ _ := 1
  blocks := by
    classical
    intro Reference History _ state result
    rw [Circuit.execute_id_mapClassical]
    have mapped := ExecutionState.mapClassical_block_matrix state
      (fun entry => (entry.1, (entry.2.1, (entry.2.2, ())))) result
    refine mapped.trans ?_
    apply Finset.sum_congr rfl
    intro original _
    simp only [Fintype.sum_unique, reference_identity,
      Matrix.conjTranspose_one, one_mul, mul_one]
    exact Execution.ite_decisions _ _ _ _

private def recordedWindows (window : WindowIndex totalBits → WindowCircuit ctx operations services)
    (outcome : WindowIndex totalBits → Type) (finite : ∀ index, Fintype (outcome index))
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
      services).Environment)
    (actual : ∀ index,
      letI := finite index
      RecordedInstrument (window index) (outcome index) environment)
    (indices : List (WindowIndex totalBits)) :
    letI := sequenceOutcomesFintype outcome finite indices
    RecordedInstrument (sequenceCode window indices) (SequenceOutcomes outcome indices)
      environment := by
  induction indices with
  | nil => exact (terminalInstrument (ctx := ctx) environment).recorded
  | cons head rest tail =>
      letI := finite head
      letI := sequenceOutcomesFintype outcome finite rest
      exact (actual head).seq tail

/-- Each original outcome and returned Store and service state feed the next real window. -/
def chronologicalRecordedInstrument
    (window : WindowIndex totalBits → WindowCircuit ctx operations services)
    (outcome : WindowIndex totalBits → Type) (finite : ∀ index, Fintype (outcome index))
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
      services).Environment)
    (actual : ∀ index,
      letI := finite index
      RecordedInstrument (window index) (outcome index) environment) :
    letI := sequenceOutcomesFintype outcome finite (schedule totalBits)
    RecordedInstrument (sequenceCode window (schedule totalBits))
      (SequenceOutcomes outcome (schedule totalBits)) environment :=
  recordedWindows window outcome finite environment actual (schedule totalBits)

/-- Every actual matrix acts on the preceding raw vector with its own incoming service record. -/
private def applyWindowColumns
    (window : WindowIndex totalBits → WindowCircuit ctx operations services)
    (outcome : WindowIndex totalBits → Type) (finite : ∀ index, Fintype (outcome index))
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
      services).Environment)
    (actual : ∀ index,
      letI := finite index
      RecordedInstrument (window index) (outcome index) environment)
    (Reference : Register) :
    (indices : List (WindowIndex totalBits)) → (Store ctx × services.HiddenState) →
      SequenceOutcomes outcome indices → HilbertVector (ctx.register.prod Reference) →
      HilbertVector (ctx.register.prod Reference)
  | [], _, _, state => state
  | index :: rest, original, outcomes, state =>
      let : Fintype (outcome index) := finite index
      let head := actual index
      let next := (head.record original outcomes.1).1
      let vector := (Instrument.referenceLift Reference
        (head.operator original outcomes.1)).applyVec state
      applyWindowColumns window outcome finite environment actual Reference rest next
        outcomes.2 vector

private lemma recordedWindows_apply
    (window : WindowIndex totalBits → WindowCircuit ctx operations services)
    (outcome : WindowIndex totalBits → Type) (finite : ∀ index, Fintype (outcome index))
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
      services).Environment)
    (actual : ∀ index,
      letI := finite index
      RecordedInstrument (window index) (outcome index) environment)
    (Reference : Register) (indices : List (WindowIndex totalBits))
    (original : Store ctx × services.HiddenState)
    (outcomes : SequenceOutcomes outcome indices)
    (state : HilbertVector (ctx.register.prod Reference)) :
    letI := sequenceOutcomesFintype outcome finite indices
    (Instrument.referenceLift Reference
      ((recordedWindows window outcome finite environment actual indices).operator
        original outcomes)).applyVec state =
      applyWindowColumns window outcome finite environment actual Reference indices original
        outcomes state := by
  induction indices generalizing original state with
  | nil =>
      change (Instrument.referenceLift Reference (1 : HilbertOperator ctx.register)).applyVec
        state = state
      rw [reference_identity, HilbertOperator.one_applyVec]
  | cons index rest tail =>
      let : Fintype (outcome index) := finite index
      let : Fintype (SequenceOutcomes outcome rest) := sequenceOutcomesFintype outcome finite rest
      let head := actual index
      let remainder := recordedWindows window outcome finite environment actual rest
      change (Instrument.referenceLift Reference ((head.seq remainder).operator original
        (outcomes.1, outcomes.2))).applyVec state = _
      rw [RecordedInstrument.seq_operator, referenceLift_mul,
        HilbertOperator.mul_applyVec]
      exact tail (head.record original outcomes.1).1 outcomes.2 _

/-- The whole stored schedule acts in reverse-paired chronological order on arbitrary Reference. -/
lemma chronologicalRecordedInstrument_apply
    (window : WindowIndex totalBits → WindowCircuit ctx operations services)
    (outcome : WindowIndex totalBits → Type) (finite : ∀ index, Fintype (outcome index))
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
      services).Environment)
    (actual : ∀ index,
      letI := finite index
      RecordedInstrument (window index) (outcome index) environment)
    (Reference : Register) (original : Store ctx × services.HiddenState)
    (outcomes : SequenceOutcomes outcome (schedule totalBits))
    (state : HilbertVector (ctx.register.prod Reference)) :
    letI := sequenceOutcomesFintype outcome finite (schedule totalBits)
    (Instrument.referenceLift Reference
      ((chronologicalRecordedInstrument window outcome finite environment actual).operator
        original outcomes)).applyVec state =
      applyWindowColumns window outcome finite environment actual Reference
        (schedule totalBits) original outcomes state :=
  recordedWindows_apply window outcome finite environment actual Reference (schedule totalBits)
    original outcomes state

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
