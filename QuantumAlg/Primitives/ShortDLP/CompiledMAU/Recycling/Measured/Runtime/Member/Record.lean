/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Allocation
import all QuantumAlg.Core.Execution.Instrument.Sequence
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Prepared.Record
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Execution
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Program
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Record

/-! # Complete two-stream record for the actual runtime member -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

open Execution Execution.Instrument ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured.Runtime
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.decEq

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

/-- The paid inverse producer uses its full actual Store and Path with identity quantum action. -/
def inverseActual (target : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment) :
    RecordedInstrument (prepareInverse caller noQuantum m ell width target modulus) Unit
      environment :=
  Prepared.classicalActual _ environment
    (Inputs.record (Stream.input caller noQuantum m ell width target)
      (Stream.input caller noQuantum m ell width modulus) environment)
    (Inputs.body_execute (Stream.input caller noQuantum m ell width target)
      (Stream.input caller noQuantum m ell width modulus) environment)

/-- The same fixed recursion records the actual second output family and every child Path. -/
def secondStageActual (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (position : Fin ell) (environment : model.Environment) :
    RecordedInstrument.Packed
      (secondStage caller noQuantum m ell width modulus position) environment :=
  Stage.actualIn caller noQuantum m ell width (Inputs.extension (width := width)) true
    (secondCell caller noQuantum m ell width) (inverseRead caller noQuantum m ell width)
    (Inputs.input (Stream.input caller noQuantum m ell width modulus)) position environment

def secondSuffixActual (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (environment : model.Environment) (remaining position : Nat)
    (bounded : position + remaining ≤ ell) :
    RecordedInstrument.Packed
      (Stream.suffixOf (secondStage caller noQuantum m ell width modulus)
        remaining position bounded) environment :=
  Stream.suffixActualOf (secondStage caller noQuantum m ell width modulus) environment
    (fun position => secondStageActual caller noQuantum m ell width modulus position environment)
    remaining position bounded

def secondStreamActual (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (environment : model.Environment) :
    RecordedInstrument.Packed (secondStream caller noQuantum m ell width modulus) environment :=
  secondSuffixActual caller noQuantum m ell width modulus environment ell 0 (by simp)

private def scopedActual (target : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment) :
    RecordedInstrument.Packed
      ((prepareInverse caller noQuantum m ell width target modulus).seq
        (secondStream caller noQuantum m ell width modulus)) environment :=
  let stream := secondStreamActual caller noQuantum m ell width modulus environment
  letI : Fintype stream.1 := stream.2.1
  ((inverseActual caller noQuantum m ell width target modulus environment).seq stream.2.2).pack

/-- The same three lexical workspaces preserve the complete produced and measured records. -/
def secondActual (target : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment) :
    RecordedInstrument.Packed (second caller noQuantum m ell width target modulus) environment :=
  let ctx := Ctx caller noQuantum m ell width
  let wordCtx := Inputs.WordCtx ctx width
  let invCtx := Inputs.InvCtx ctx width
  packedWorkspace ctx.canonicalFreshKey (.unsignedWord width) ctx.canonicalFreshKey_fresh
    (packedWorkspace wordCtx.canonicalFreshKey (.unsignedWord width) wordCtx.canonicalFreshKey_fresh
      (packedWorkspace invCtx.canonicalFreshKey .bit invCtx.canonicalFreshKey_fresh
        (scopedActual caller noQuantum m ell width target modulus environment)))

/-- The real recorded second matrix reads the Store returned by the paid inverse producer. -/
lemma secondActual_operator (target : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment) :
    let stream := secondStreamActual caller noQuantum m ell width modulus environment
    let chosen := secondActual caller noQuantum m ell width target modulus environment
    letI : Fintype stream.1 := stream.2.1
    letI : Fintype chosen.1 := chosen.2.1
    ∀ (original : Store (Ctx caller noQuantum m ell width) × model.HiddenState)
      (outcome : stream.1),
      let produced := Inputs.record (Stream.input caller noQuantum m ell width target)
        (Stream.input caller noQuantum m ell width modulus) environment
        (Inputs.entered (width := width) original.1, original.2)
      chosen.2.2.operator original (((), outcome) : chosen.1) =
        stream.2.2.operator produced.1 outcome := by
  intros
  exact mul_one _

/-- Closing the inverse scope retains both the complete preparation path and the measured path. -/
lemma secondActual_path (target : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment) :
    let stream := secondStreamActual caller noQuantum m ell width modulus environment
    let chosen := secondActual caller noQuantum m ell width target modulus environment
    letI : Fintype stream.1 := stream.2.1
    letI : Fintype chosen.1 := chosen.2.1
    ∀ (original : Store (Ctx caller noQuantum m ell width) × model.HiddenState)
      (outcome : stream.1),
      let produced := Inputs.record (Stream.input caller noQuantum m ell width target)
        (Stream.input caller noQuantum m ell width modulus) environment
        (Inputs.entered (width := width) original.1, original.2)
      (chosen.2.2.record original (((), outcome) : chosen.1)).2 =
        (produced.2, (stream.2.2.record produced.1 outcome).2) := by
  intros
  rfl

/-- The runtime member composes the second branch on the actual returned first Store and state. -/
def actual (generator target : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment) :
    RecordedInstrument.Packed
      (program caller noQuantum m ell width generator target modulus) environment :=
  let first := Stream.actual caller noQuantum m ell width generator modulus environment
  let second := secondActual caller noQuantum m ell width target modulus environment
  letI : Fintype first.1 := first.2.1
  letI : Fintype second.1 := second.2.1
  (first.2.2.seq second.2.2).pack

/-- The result uses the actual first return as the input to the entire second scope. -/
lemma actual_record (generator target : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment) :
    let first := Stream.actual caller noQuantum m ell width generator modulus environment
    let second := secondActual caller noQuantum m ell width target modulus environment
    let chosen := actual caller noQuantum m ell width generator target modulus environment
    letI : Fintype first.1 := first.2.1
    letI : Fintype second.1 := second.2.1
    letI : Fintype chosen.1 := chosen.2.1
    ∀ (original : Store (Ctx caller noQuantum m ell width) × model.HiddenState)
      (left : first.1) (right : second.1),
      let middle := first.2.2.record original left
      let after := second.2.2.record middle.1 right
      chosen.2.2.record original ((left, right) : chosen.1) = (after.1, (middle.2, after.2)) := by
  intros
  rfl

/-- The second actual matrix consumes the first stage family's complete return. -/
lemma actual_operator (generator target : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment) :
    let first := Stream.actual caller noQuantum m ell width generator modulus environment
    let second := secondActual caller noQuantum m ell width target modulus environment
    let chosen := actual caller noQuantum m ell width generator target modulus environment
    letI : Fintype first.1 := first.2.1
    letI : Fintype second.1 := second.2.1
    letI : Fintype chosen.1 := chosen.2.1
    ∀ (original : Store (Ctx caller noQuantum m ell width) × model.HiddenState)
      (left : first.1) (right : second.1),
      let middle := first.2.2.record original left
      chosen.2.2.operator original ((left, right) : chosen.1) =
        second.2.2.operator middle.1 right * first.2.2.operator original left := by
  intros
  rfl

/-- Each output block retains arbitrary Reference, prior History and complete actual Paths. -/
lemma actual_blocks (generator target : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment) :
    let chosen := actual caller noQuantum m ell width generator target modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ (Reference : Register) (History : Type) [Fintype History]
      (state : State (Ctx caller noQuantum m ell width) Reference (model.HiddenState × History))
      result,
      (((program caller noQuantum m ell width generator target modulus).execute environment
        Reference state).block result).matrix =
      ∑ original, ∑ outcome,
        if sourceFullRetainedRecord chosen.2.2.record original outcome = result then
          referenceLift Reference (chosen.2.2.operator (original.1, original.2.1) outcome) *
            (state.block original).matrix *
              (referenceLift Reference
                (chosen.2.2.operator (original.1, original.2.1) outcome)).conjTranspose
        else 0 := by
  dsimp only
  intro Reference History historyFinite state result
  let chosen := actual caller noQuantum m ell width generator target modulus environment
  let : Fintype chosen.1 := chosen.2.1
  exact chosen.2.2.blocks Reference state result

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
