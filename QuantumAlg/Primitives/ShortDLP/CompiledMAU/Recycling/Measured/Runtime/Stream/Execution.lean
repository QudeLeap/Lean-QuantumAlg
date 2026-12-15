/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Record
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation.Observation
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Frame
import all QuantumAlg.Core.Execution.Store.Read
import all QuantumAlg.Core.Execution.Instrument.Recorded.Vector

/-! # Actual stored-base semiclassical stream execution

Only public chronology selects code. Actual modulus/base reads retain N=1, even and full-capacity
moduli. The original physical bank, all returned records and arbitrary references remain present.
Width zero retains each whole Stage's real H/feedback/H/MZ/reset; it is not a whole-stream identity.
The source follows the unchanged semiclassical order [GN96, 9511007.tex:214-266].
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream
noncomputable section
open Execution Execution.Instrument EncodedBit
open EncodedBit.MeasuredUncompute
open MAU.Addition.Gidney.Measured.Instruction
open ShortDLP.CompiledMAU.Recycling
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction
open MAU.Exponentiation.Gidney.Measured.Runtime
open NormalizedVector ClassicalRoutines.Modular
open scoped BigOperators
attribute [local instance] Classical.decEq

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

/-- Both public width cases restore the complete caller Store before measurement. -/
private lemma power_store
    (base : CInputRef (Ctx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (Ctx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (index : Nat) (environment : model.Environment) :
    let chosen := Power.actual (oracles := .empty) (services := .empty)
      (Physical.qubits width) (context_wires caller noQuantum m ell width) index environment
      (Stage.frame width) base modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.1 = original.1 := by
  cases width with
  | zero =>
      dsimp only
      intro original outcome
      rfl
  | succ width =>
      exact Power.power_positive_store (oracles := .empty) (services := .empty)
        (Physical.layout (width + 1)) (Physical.qubits (width + 1))
        (context_wires caller noQuantum m ell (width + 1)) base modulus index environment

/-- The genuine Stage writes exactly its actual measured tag to the original output. -/
private lemma stage_store (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (Ctx caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (Ctx caller noQuantum m ell width) (.unsignedWord width))
    (modulus : CInputRef (Ctx caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (position : Fin bits) (environment : model.Environment) :
    let chosen := Stage.actual caller noQuantum m ell width inverse outputs base modulus
      position environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.1 =
      original.1.write (finiteOutput (control_qubit caller noQuantum m ell width)
        (outputs position)) (.finite outcome.2.2) := by
  dsimp only
  intro original outcome
  have same := power_store caller noQuantum m ell width base modulus position.rev.val
    environment original outcome.2.1
  exact congrArg (fun store : Store (Ctx caller noQuantum m ell width) =>
    store.write (finiteOutput (control_qubit caller noQuantum m ell width) (outputs position))
      (.finite outcome.2.2)) same

/-- Existing physical freshness separates original inputs from the output bank. -/
private lemma firstCell_free {shape : CShape} (ref : CInputRef caller shape)
    (position : Fin (ell + m)) :
    (firstCell caller noQuantum m ell width position).key ∉
      (input caller noQuantum m ell width ref).storageKeys := by
  exact MeasurementCells.reference_not_mem_liftInput 2 _ _ _

/-- Every actual Stage preserves original caller reads without a frame promise. -/
private lemma stage_read (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (position : Fin (ell + m))
    (environment : model.Environment) {shape : CShape} (ref : CInputRef caller shape) :
    let chosen := Stage.actual caller noQuantum m ell width true
      (firstCell caller noQuantum m ell width)
      (input caller noQuantum m ell width base) (input caller noQuantum m ell width modulus)
      position environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.1.read
      (input caller noQuantum m ell width ref) =
        original.1.read (input caller noQuantum m ell width ref) := by
  dsimp only
  intro original outcome
  have same := stage_store caller noQuantum m ell width true
    (firstCell caller noQuantum m ell width)
    (input caller noQuantum m ell width base) (input caller noQuantum m ell width modulus)
    position environment original outcome
  exact (congrArg (fun store : Store (Ctx caller noQuantum m ell width) =>
    store.read (input caller noQuantum m ell width ref)) same).trans
      (Store.read_write_of_not_mem_storageKeys original.1 _ _ _
        (by simpa only [finiteOutput_key] using
          firstCell_free caller noQuantum m ell width ref position))

/-- Two actual Stages compose on the true first returned Store and Hidden state. -/
private lemma two_operator (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment) :
    let first := Stage.actual caller noQuantum 1 1 width true
      (firstCell caller noQuantum 1 1 width)
      (input caller noQuantum 1 1 width base) (input caller noQuantum 1 1 width modulus)
      (0 : Fin 2) environment
    let last := Stage.actual caller noQuantum 1 1 width true
      (firstCell caller noQuantum 1 1 width)
      (input caller noQuantum 1 1 width base) (input caller noQuantum 1 1 width modulus)
      (1 : Fin 2) environment
    let chosen := actual caller noQuantum 1 1 width base modulus environment
    letI : Fintype first.1 := first.2.1
    letI : Fintype last.1 := last.2.1
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, chosen.2.2.operator original outcome =
      last.2.2.operator (first.2.2.record original outcome.1).1 outcome.2.1 *
        first.2.2.operator original outcome.1 := by
  dsimp only
  intro original outcome
  change (1 * _) * _ = _
  rw [one_mul]
  rfl

/-- The final identity retains the actual second returned record. -/
private lemma two_record (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment) :
    let first := Stage.actual caller noQuantum 1 1 width true
      (firstCell caller noQuantum 1 1 width)
      (input caller noQuantum 1 1 width base) (input caller noQuantum 1 1 width modulus)
      (0 : Fin 2) environment
    let last := Stage.actual caller noQuantum 1 1 width true
      (firstCell caller noQuantum 1 1 width)
      (input caller noQuantum 1 1 width base) (input caller noQuantum 1 1 width modulus)
      (1 : Fin 2) environment
    let chosen := actual caller noQuantum 1 1 width base modulus environment
    let : Fintype first.1 := first.2.1
    let : Fintype last.1 := last.2.1
    let : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1 =
      (last.2.2.record (first.2.2.record original outcome.1).1 outcome.2.1).1 := by
  dsimp only
  intro original outcome
  rfl

/-- Two actual Stages preserve every original caller read. -/
private lemma two_read (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment)
    {shape : CShape} (observed : CInputRef caller shape) :
    let chosen := actual caller noQuantum 1 1 width base modulus environment
    let : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.1.read
      (input caller noQuantum 1 1 width observed) =
        original.1.read (input caller noQuantum 1 1 width observed) := by
  dsimp only
  intro original outcome
  let first := Stage.actual caller noQuantum 1 1 width true
    (firstCell caller noQuantum 1 1 width)
    (input caller noQuantum 1 1 width base) (input caller noQuantum 1 1 width modulus)
    (0 : Fin 2) environment
  let : Fintype first.1 := first.2.1
  have finish := two_record caller noQuantum width base modulus environment original outcome
  have firstRead := stage_read caller noQuantum 1 1 width base modulus (0 : Fin 2)
    environment observed original outcome.1
  have lastRead := stage_read caller noQuantum 1 1 width base modulus (1 : Fin 2)
    environment observed (first.2.2.record original outcome.1).1 outcome.2.1
  exact (congrArg (fun result : Store (Ctx caller noQuantum 1 1 width) × model.HiddenState =>
    result.1.read (input caller noQuantum 1 1 width observed)) finish).trans
      (lastRead.trans firstRead)

/-- The actual newly written output is the genuine MZ tag. -/
private lemma stage_written (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (position : Fin (ell + m))
    (environment : model.Environment) :
    let chosen := Stage.actual caller noQuantum m ell width true
      (firstCell caller noQuantum m ell width)
      (input caller noQuantum m ell width base) (input caller noQuantum m ell width modulus)
      position environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.1.read
      (.storage (firstCell caller noQuantum m ell width position).toCStorageRef) =
      .finite (Stage.measuredOutcome caller noQuantum m ell width true
        (firstCell caller noQuantum m ell width)
        (input caller noQuantum m ell width base) (input caller noQuantum m ell width modulus)
        position environment outcome) := by
  dsimp only
  intro original outcome
  have same := stage_store caller noQuantum m ell width true
    (firstCell caller noQuantum m ell width)
    (input caller noQuantum m ell width base) (input caller noQuantum m ell width modulus)
    position environment original outcome
  refine (congrArg (fun store : Store (Ctx caller noQuantum m ell width) =>
    store.read (.storage (firstCell caller noQuantum m ell width position).toCStorageRef))
      same).trans ?_
  rw [finiteOutput_write, Store.read_write_same]
  rfl

/-- The actual second feedback consumes the measurement just written by the first. -/
private lemma new_feedback (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment) :
    let first := Stage.actual caller noQuantum 1 1 width true
      (firstCell caller noQuantum 1 1 width)
      (input caller noQuantum 1 1 width base) (input caller noQuantum 1 1 width modulus)
      (0 : Fin 2) environment
    let : Fintype first.1 := first.2.1
    ∀ original outcome,
      feedbackScalar caller noQuantum 1 1 width true (firstCell caller noQuantum 1 1 width)
        (1 : Fin 2) 1 le_rfl (first.2.2.record original outcome).1.1 =
      Recycling.FeedbackCarrier.selectedScalar true 0
        (.finite (Stage.measuredOutcome caller noQuantum 1 1 width true
          (firstCell caller noQuantum 1 1 width) (input caller noQuantum 1 1 width base)
          (input caller noQuantum 1 1 width modulus) (0 : Fin 2) environment outcome)) := by
  dsimp only
  intro original outcome
  simp only [feedbackScalar, mul_one]
  exact congrArg (Recycling.FeedbackCarrier.selectedScalar true 0)
    (stage_written caller noQuantum 1 1 width base modulus (0 : Fin 2) environment original
      outcome)

/-- Complete CQ blocks preserve arbitrary Reference, Hidden state and History. -/
private lemma two_blocks (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment) :
    let chosen := actual caller noQuantum 1 1 width base modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ (Reference : Register) (History : Type) [Fintype History]
      (state : State (Ctx caller noQuantum 1 1 width) Reference (model.HiddenState × History))
      result,
      (((program caller noQuantum 1 1 width base modulus).execute environment Reference
        state).block result).matrix =
      ∑ original, ∑ outcome,
        if sourceFullRetainedRecord chosen.2.2.record original outcome = result then
          referenceLift Reference (chosen.2.2.operator (original.1, original.2.1) outcome) *
            (state.block original).matrix *
              (referenceLift Reference
                (chosen.2.2.operator (original.1, original.2.1) outcome)).conjTranspose
        else 0 := by
  dsimp only
  intro Reference History _ state result
  let chosen := actual caller noQuantum 1 1 width base modulus environment
  let : Fintype chosen.1 := chosen.2.1
  exact chosen.2.2.blocks Reference state result

/-- Every suffix preserves original caller reads through its true chronological Stores. -/
lemma suffix_read (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment)
    {shape : CShape} (observed : CInputRef caller shape) (remaining : Nat) :
    ∀ position (bounded : position + remaining ≤ ell + m),
    let chosen := suffixActual caller noQuantum m ell width base modulus environment
      remaining position bounded
    let : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.1.read
      (input caller noQuantum m ell width observed) =
      original.1.read (input caller noQuantum m ell width observed) := by
  induction remaining with
  | zero =>
      intro position bounded
      dsimp only
      intro original outcome
      rfl
  | succ remaining ih =>
      intro position bounded
      dsimp only
      intro original outcome
      let head := Stage.actual caller noQuantum m ell width true
        (firstCell caller noQuantum m ell width)
        (input caller noQuantum m ell width base) (input caller noQuantum m ell width modulus)
        (⟨position, by omega⟩ : Fin (ell + m)) environment
      let tail := suffixActual caller noQuantum m ell width base modulus environment
        remaining (position + 1) (by omega)
      let : Fintype head.1 := head.2.1
      let : Fintype tail.1 := tail.2.1
      have later := ih (position + 1) (by omega) (head.2.2.record original outcome.1).1 outcome.2
      have earlier := stage_read caller noQuantum m ell width base modulus
        ⟨position, by omega⟩ environment observed original outcome.1
      exact later.trans earlier

/-- The complete stream derives unchanged original inputs without any caller frame promise. -/
lemma program_read (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment)
    {shape : CShape} (observed : CInputRef caller shape) :
    let chosen := actual caller noQuantum m ell width base modulus environment
    let : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.1.read
      (input caller noQuantum m ell width observed) =
      original.1.read (input caller noQuantum m ell width observed) :=
  suffix_read caller noQuantum m ell width base modulus environment observed (ell + m) 0 (by omega)

/-- Every suffix keeps complete CQ blocks with arbitrary Reference, Hidden state and History. -/
lemma suffix_blocks (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment)
    (remaining position : Nat) (bounded : position + remaining ≤ ell + m) :
    let chosen := suffixActual caller noQuantum m ell width base modulus environment
      remaining position bounded
    let : Fintype chosen.1 := chosen.2.1
    ∀ (Reference : Register) (History : Type) [Fintype History]
      (state : State (Ctx caller noQuantum m ell width) Reference (model.HiddenState × History))
      result,
      (((suffix caller noQuantum m ell width base modulus remaining position bounded).execute
        environment Reference state).block result).matrix =
      ∑ original, ∑ outcome,
        if sourceFullRetainedRecord chosen.2.2.record original outcome = result then
          referenceLift Reference (chosen.2.2.operator (original.1, original.2.1) outcome) *
            (state.block original).matrix *
              (referenceLift Reference
                (chosen.2.2.operator (original.1, original.2.1) outcome)).conjTranspose
        else 0 := by
  intro chosen finite Reference History finiteHistory state result
  exact chosen.2.2.blocks Reference state result

/-- The complete stream has the same full retained CQ equation on its actual code. -/
lemma actual_blocks (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment) :
    let chosen := actual caller noQuantum m ell width base modulus environment
    let : Fintype chosen.1 := chosen.2.1
    ∀ (Reference : Register) (History : Type) [Fintype History]
      (state : State (Ctx caller noQuantum m ell width) Reference (model.HiddenState × History))
      result,
      (((program caller noQuantum m ell width base modulus).execute environment Reference
        state).block result).matrix =
      ∑ original, ∑ outcome,
        if sourceFullRetainedRecord chosen.2.2.record original outcome = result then
          referenceLift Reference (chosen.2.2.operator (original.1, original.2.1) outcome) *
            (state.block original).matrix *
              (referenceLift Reference
                (chosen.2.2.operator (original.1, original.2.1) outcome)).conjTranspose
        else 0 :=
  suffix_blocks caller noQuantum m ell width base modulus environment (ell + m) 0 (by omega)

end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream
