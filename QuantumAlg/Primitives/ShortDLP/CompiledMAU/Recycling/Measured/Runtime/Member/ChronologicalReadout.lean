/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Readout.Chronological
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Record
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Scoped.Word
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Execution

/-!
# Chronological measurement tags of the actual runtime streams

Each tag is the physical measurement in the recorded stage outcome. The two
actual suffixes implement the ordered writes in the original measured bank
[GN96, 9511007.tex:214-266].
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

noncomputable section

open Execution Execution.Instrument
open MAU.Addition.Gidney.Measured.Instruction
open ShortDLP.CompiledMAU.Recycling.Measured
open QuantumFourierTransform.Semiclassical (Bits tupleCoordinates)

/-- Project the physical measurements in exactly the order of the recorded suffix. -/
def suffixTagsOf {ctx : RuntimeCtx .quantum} {bits : Nat}
    (stage : Fin bits → Circuit model ctx ctx) (environment : model.Environment)
    (actualStage : ∀ index, RecordedInstrument.Packed (stage index) environment)
    (tag : ∀ index, (actualStage index).1 → Fin 2) :
    (remaining position : Nat) → (bounded : position + remaining ≤ bits) →
      (Stream.suffixActualOf stage environment actualStage remaining position bounded).1 →
        Bits remaining
  | 0, _, _, _ => ()
  | remaining + 1, position, _, outcome =>
      (tag ⟨position, by omega⟩ outcome.1,
        suffixTagsOf stage environment actualStage tag remaining (position + 1) (by omega)
          outcome.2)

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

private abbrev Outer := context caller noQuantum m ell width

/-- The actual recursive record uses the ordered output writes under a Store projection. -/
lemma suffix_projected_store {ctx : RuntimeCtx .quantum} {bits : Nat}
    (selection : Fin bits → Fin (resultBits m ell))
    (stage : Fin bits → Circuit model ctx ctx) (environment : model.Environment)
    (actualStage : ∀ index, RecordedInstrument.Packed (stage index) environment)
    (tag : ∀ index, (actualStage index).1 → Fin 2)
    (project : Store ctx → Store (Outer caller noQuantum m ell width))
    (stageWrite : ∀ index,
      let head := actualStage index
      letI : Fintype head.1 := head.2.1
      ∀ before outcome,
        project (head.2.2.record before outcome).1.1 =
          (project before.1).write (resultCell caller noQuantum m ell width (selection index))
            (.finite (tag index outcome))) :
    ∀ (remaining position : Nat) (bounded : position + remaining ≤ bits),
      let actual := Stream.suffixActualOf stage environment actualStage remaining position bounded
      letI : Fintype actual.1 := actual.2.1
      ∀ before outcome, project (actual.2.2.record before outcome).1.1 =
        exponentOutputStore caller noQuantum m ell width selection remaining position bounded
          (project before.1)
          (suffixTagsOf stage environment actualStage tag remaining position bounded outcome) := by
  intro remaining
  induction remaining with
  | zero =>
      intro position bounded
      dsimp only
      intros
      rfl
  | succ remaining induction =>
      intro position bounded
      dsimp only
      intro before outcome
      let index : Fin bits := ⟨position, by omega⟩
      let head := actualStage index
      let : Fintype head.1 := head.2.1
      let middle := (head.2.2.record before outcome.1).1
      let readout := suffixTagsOf stage environment actualStage tag remaining (position + 1)
        (by omega) outcome.2
      exact (induction (position + 1) (by omega) middle outcome.2).trans
        (congrArg (fun store =>
          exponentOutputStore caller noQuantum m ell width selection remaining (position + 1)
            (by omega) store readout) (stageWrite index before outcome.1))

section First

variable (base : CInputRef caller (.unsignedWord width))
  (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment)

private abbrev firstStage :=
  Stage.program caller noQuantum m ell width true
    (firstCell caller noQuantum m ell width) (Stream.input caller noQuantum m ell width base)
    (Stream.input caller noQuantum m ell width modulus)

private abbrev firstActualStage (position : Fin (ell + m)) :=
  Stage.actual caller noQuantum m ell width true
    (firstCell caller noQuantum m ell width) (Stream.input caller noQuantum m ell width base)
    (Stream.input caller noQuantum m ell width modulus) position environment

private abbrev firstTag (position : Fin (ell + m)) :=
  Stage.measuredOutcome caller noQuantum m ell width true
    (firstCell caller noQuantum m ell width) (Stream.input caller noQuantum m ell width base)
    (Stream.input caller noQuantum m ell width modulus) position environment

/-- The value of every measured tag in the actual first suffix. -/
def firstTags (remaining position : Nat) (bounded : position + remaining ≤ ell + m)
    (outcome :
      (Stream.suffixActual caller noQuantum m ell width base modulus environment
        remaining position bounded).1) : Bits remaining :=
  suffixTagsOf (firstStage caller noQuantum m ell width base modulus) environment
    (firstActualStage caller noQuantum m ell width base modulus environment)
    (firstTag caller noQuantum m ell width base modulus environment)
    remaining position bounded outcome

/-- The actual first suffix changes the caller Store by its own tagged writes. -/
lemma first_suffix_store (remaining position : Nat) (bounded : position + remaining ≤ ell + m) :
    let actual := Stream.suffixActual caller noQuantum m ell width base modulus environment
      remaining position bounded
    letI : Fintype actual.1 := actual.2.1
    ∀ before outcome, (actual.2.2.record before outcome).1.1 =
      exponentOutputStore caller noQuantum m ell width (Fin.castAdd ell)
        remaining position bounded before.1
        (firstTags caller noQuantum m ell width base modulus environment
          remaining position bounded outcome) := by
  refine suffix_projected_store caller noQuantum m ell width (Fin.castAdd ell)
    (firstStage caller noQuantum m ell width base modulus) environment
    (firstActualStage caller noQuantum m ell width base modulus environment)
    (firstTag caller noQuantum m ell width base modulus environment) id ?_
    remaining position bounded
  intro index
  dsimp only
  intro before outcome
  exact (Stream.stage_store caller noQuantum m ell width true
    (firstCell caller noQuantum m ell width) (Stream.input caller noQuantum m ell width base)
    (Stream.input caller noQuantum m ell width modulus) index environment before outcome).trans
      (finiteOutput_write (control_qubit caller noQuantum m ell width)
        (firstCell caller noQuantum m ell width index) before.1 outcome.2.2)

/-- The complete first stream returns each actual tag in its own original cell. -/
lemma first_actual_cell :
    let actual := Stream.actual caller noQuantum m ell width base modulus environment
    letI : Fintype actual.1 := actual.2.1
    ∀ before outcome (index : Fin (ell + m)),
      (actual.2.2.record before outcome).1.1.read
          (.storage (firstCell caller noQuantum m ell width index).toCStorageRef) =
        .finite (tupleCoordinates (ell + m)
          (firstTags caller noQuantum m ell width base modulus environment (ell + m) 0
            (by omega) outcome) index) := by
  dsimp only
  intro before outcome index
  have written := first_suffix_store caller noQuantum m ell width base modulus environment
    (ell + m) 0 (by omega) before outcome
  exact (congrArg (fun store : Store (Outer caller noQuantum m ell width) =>
    store.read (.storage (firstCell caller noQuantum m ell width index).toCStorageRef))
    written).trans (exponentOutputStore_read caller noQuantum m ell width (Fin.castAdd ell)
      (Fin.castAdd_injective _ _) before.1 _ index)

end First

section Second

variable (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment)

private abbrev secondTag (position : Fin ell)
    (outcome : (secondStageActual caller noQuantum m ell width modulus position environment).1) :
    Fin 2 :=
  exponentReadoutEquiv caller noQuantum m ell width outcome.2.2

private abbrev scopedProjection (store : Store (ScopedCtx caller noQuantum m ell width)) :
    Store (Outer caller noQuantum m ell width) :=
  ((Inputs.extension (width := width)).contextEmbedding.store store).1

/-- The value of every measured tag in the actual suffix with the paid inverse live. -/
def secondTags (remaining position : Nat) (bounded : position + remaining ≤ ell)
    (outcome :
      (secondSuffixActual caller noQuantum m ell width modulus environment
        remaining position bounded).1) : Bits remaining :=
  suffixTagsOf (secondStage caller noQuantum m ell width modulus) environment
    (fun index => secondStageActual caller noQuantum m ell width modulus index environment)
    (secondTag caller noQuantum m ell width modulus environment)
    remaining position bounded outcome

/-- The single scoped stage writes its actual measured tag to the original bank. -/
lemma second_stage_projected_store
    (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)
    (index : Fin ell) :
    let actual := secondStageActual caller noQuantum m ell (width + 1) modulus index environment
    letI : Fintype actual.1 := actual.2.1
    ∀ before outcome,
      scopedProjection caller noQuantum m ell (width + 1) (actual.2.2.record before outcome).1.1 =
        (scopedProjection caller noQuantum m ell (width + 1) before.1).write
          (secondCell caller noQuantum m ell (width + 1) index)
          (.finite (secondTag caller noQuantum m ell (width + 1) modulus environment index
            outcome)) := by
  dsimp only
  intro before outcome
  let extension := Inputs.extension (ctx := Outer caller noQuantum m ell (width + 1))
    (width := width + 1)
  let output := secondCell caller noQuantum m ell (width + 1) index
  have same := Stage.stage_store_in caller noQuantum m ell width true
    (secondCell caller noQuantum m ell (width + 1)) (inverseRead caller noQuantum m ell (width + 1))
    (Inputs.input (Stream.input caller noQuantum m ell (width + 1) modulus))
    index environment before outcome
  have projected := congrArg
    (fun store => (extension.contextEmbedding.store store).1) same
  rw [Equiv.apply_symm_apply] at projected
  exact projected.trans (finiteOutput_write (control_qubit caller noQuantum m ell (width + 1))
    output (scopedProjection caller noQuantum m ell (width + 1) before.1) outcome.2.2)

/-- The projected second suffix writes its own tags on the original measured bank. -/
lemma second_suffix_store
    (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)
    (remaining position : Nat)
    (bounded : position + remaining ≤ ell) :
    let actual := secondSuffixActual caller noQuantum m ell (width + 1) modulus environment
      remaining position bounded
    letI : Fintype actual.1 := actual.2.1
    ∀ before outcome,
      scopedProjection caller noQuantum m ell (width + 1) (actual.2.2.record before outcome).1.1 =
        exponentOutputStore caller noQuantum m ell (width + 1) (Fin.natAdd (ell + m))
          remaining position bounded (scopedProjection caller noQuantum m ell (width + 1) before.1)
          (secondTags caller noQuantum m ell (width + 1) modulus environment
            remaining position bounded outcome) := by
  refine suffix_projected_store caller noQuantum m ell (width + 1) (Fin.natAdd (ell + m))
    (secondStage caller noQuantum m ell (width + 1) modulus) environment
    (fun index => secondStageActual caller noQuantum m ell (width + 1) modulus index environment)
    (secondTag caller noQuantum m ell (width + 1) modulus environment)
    (scopedProjection caller noQuantum m ell (width + 1)) ?_ remaining position bounded
  exact second_stage_projected_store caller noQuantum m ell width modulus environment

/-- The complete scoped second stream returns each actual tag in its original cell. -/
lemma second_actual_cell
    (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment) :
    let actual := secondStreamActual caller noQuantum m ell (width + 1) modulus environment
    letI : Fintype actual.1 := actual.2.1
    ∀ before outcome (index : Fin ell),
      Store.read
          (scopedProjection caller noQuantum m ell (width + 1)
            (actual.2.2.record before outcome).1.1)
          (.storage (secondCell caller noQuantum m ell (width + 1) index).toCStorageRef) =
        .finite (tupleCoordinates ell
          (secondTags caller noQuantum m ell (width + 1) modulus environment ell 0
            (by simp) outcome) index) := by
  dsimp only
  intro before outcome index
  have written := second_suffix_store caller noQuantum m ell width modulus environment
    ell 0 (by simp) before outcome
  exact (congrArg (fun store : Store (Outer caller noQuantum m ell (width + 1)) =>
    store.read (.storage (secondCell caller noQuantum m ell (width + 1) index).toCStorageRef))
    written).trans (exponentOutputStore_read caller noQuantum m ell (width + 1)
      (Fin.natAdd (ell + m)) (fun _ _ same => Fin.ext (Nat.add_left_cancel (congrArg Fin.val same)))
      (scopedProjection caller noQuantum m ell (width + 1) before.1) _ index)

end Second

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
