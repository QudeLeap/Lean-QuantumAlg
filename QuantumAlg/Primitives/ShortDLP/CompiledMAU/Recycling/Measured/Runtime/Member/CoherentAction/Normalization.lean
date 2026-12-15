/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.CoherentAction.Stage
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.MeasurementFiber
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Arithmetic

/-! # Normalized actions for the first and scoped measured stages -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

noncomputable section

open Execution Execution.Instrument
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Multiplication.Gidney.Measured
open MAU.Addition.Gidney.Measured.Instruction
open scoped BigOperators

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

section First

variable (generator : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)

private def firstAdmitted (N : Nat) (unit : (ZMod N)ˣ)
    (entry : Store (KernelCtx caller noQuantum m ell width) × model.HiddenState) : Prop :=
  (entry.1.read (firstModulus caller noQuantum m ell width modulus)).toNat = N ∧
    (entry.1.read (firstBase caller noQuantum m ell width generator)).toNat = (unit : ZMod N).val

private lemma first_normalized_stage_law (index : Fin (ell + m)) (N : Nat)
    (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1)) (unit : (ZMod N)ˣ) :
    NormalizedStageLaw caller noQuantum m ell width
      (firstActualStage caller noQuantum m ell (width + 1) generator modulus environment index)
      index (Fin.castAdd ell) N positive fitted unit
      (context_wires caller noQuantum m ell (width + 1)) id
      (firstAdmitted caller noQuantum m ell width generator modulus N unit)
      (firstTag caller noQuantum m ell (width + 1) generator modulus environment index)
      (firstStageScalar caller noQuantum m ell width generator modulus index environment) := by
  dsimp only [NormalizedStageLaw, LeadingColumn]
  intro entry label legal ref sourceLabel refLabel
  obtain ⟨same, readBase⟩ := legal
  subst N
  let ctx := KernelCtx caller noQuantum m ell width
  let wires := context_wires caller noQuantum m ell (width + 1)
  have factored := first_stage_scalar_action caller noQuantum m ell width generator modulus index
    environment entry positive fitted unit readBase label ref
    (Stream.canonicalWord (width + 1) _ fitted sourceLabel) refLabel sourceLabel.isLt
  let feedback := feedbackScalar caller noQuantum m ell (width + 1) true
    (firstCell caller noQuantum m ell (width + 1)) index index.val le_rfl entry.1
  let measured := firstTag caller noQuantum m ell (width + 1) generator modulus environment
    index label
  have canonical := Stream.stageImage_canonical ctx (width + 1) _ wires positive fitted unit
    index.rev.val ref sourceLabel refLabel 1 feedback measured
  exact factored.trans (congrArg (fun vector =>
    firstStageScalar caller noQuantum m ell width generator modulus index environment
      entry label • vector) canonical)

end First

section Second

variable (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)

private def secondAdmitted (N : Nat) (unit : (ZMod N)ˣ)
    (entry : Store (ScopedCtx caller noQuantum m ell (width + 1)) × model.HiddenState) :
    Prop :=
  (entry.1.read (secondModulus caller noQuantum m ell width modulus)).toNat = N ∧
    (entry.1.read (secondBase caller noQuantum m ell width)).toNat = (unit : ZMod N).val

private lemma second_stage_normalized
    (index : Fin ell) (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1))
    (unit : (ZMod N)ˣ) (before : Store (ScopedCtx caller noQuantum m ell (width + 1)) ×
      model.HiddenState)
    (admitted : secondAdmitted caller noQuantum m ell width modulus N unit before)
    (outcome : (secondStageActual caller noQuantum m ell (width + 1) modulus index environment).1)
    (Reference : Register) (source : Fin N) (reference : Reference.Index) :
    let actual := secondStageActual caller noQuantum m ell (width + 1) modulus index environment
    let : Fintype actual.1 := actual.2.1
    let ctx := KernelCtx caller noQuantum m ell width
    let wires := context_wires caller noQuantum m ell (width + 1)
    (referenceLift Reference (actual.2.2.operator before outcome)).applyVec
      (EncodedPower.wordKet ctx (width + 1) wires Reference 0
        (Stream.canonicalWord (width + 1) N fitted source) reference) =
      secondStageScalar caller noQuantum m ell width modulus index environment before outcome •
        Stream.stageCanonicalVector ctx (width + 1) wires N positive fitted unit index.rev.val
          Reference source reference
          (coefficientAt caller noQuantum m ell width (Fin.natAdd (ell + m)) index
            (scopedProjection caller noQuantum m ell (width + 1) before.1)
            (secondTag caller noQuantum m ell (width + 1) modulus environment index outcome)) := by
  obtain ⟨readModulus, readBase⟩ := admitted
  subst N
  intro actual _ ctx wires
  have factored := second_stage_scalar_action caller noQuantum m ell width modulus index
    environment before positive fitted unit readBase outcome Reference
    (Stream.canonicalWord (width + 1) _ fitted source) reference source.isLt
  exact factored.trans (congrArg (fun vector =>
    secondStageScalar caller noQuantum m ell width modulus index environment
      before outcome • vector)
    (Stream.stageImage_canonical ctx (width + 1) _ wires positive fitted unit
      index.rev.val Reference source reference 1 _ _))

private lemma second_normalized_stage_law (index : Fin ell) (N : Nat)
    (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1)) (unit : (ZMod N)ˣ) :
    NormalizedStageLaw caller noQuantum m ell width
      (secondStageActual caller noQuantum m ell (width + 1) modulus index environment)
      index (Fin.natAdd (ell + m)) N positive fitted unit
      (context_wires caller noQuantum m ell (width + 1))
      (scopedProjection caller noQuantum m ell (width + 1))
      (secondAdmitted caller noQuantum m ell width modulus N unit)
      (secondTag caller noQuantum m ell (width + 1) modulus environment index)
      (secondStageScalar caller noQuantum m ell width modulus index environment) := by
  dsimp only [NormalizedStageLaw, LeadingColumn]
  intro entry label legal Reference source reference
  exact second_stage_normalized caller noQuantum m ell width modulus environment index
    N positive fitted unit entry legal label Reference source reference

private lemma second_stage_admitted (N : Nat) (unit : (ZMod N)ˣ) (index : Fin ell) :
    let stage := secondStageActual caller noQuantum m ell (width + 1) modulus index environment
    letI : Fintype stage.1 := stage.2.1
    ∀ entry label, secondAdmitted caller noQuantum m ell width modulus N unit entry →
      secondAdmitted caller noQuantum m ell width modulus N unit
        (stage.2.2.record entry label).1 := by
  dsimp only
  intro entry label legal
  have keep := second_stage_reads caller noQuantum m ell width modulus index environment entry label
  exact ⟨(congrArg CShape.Value.toNat keep.2).trans legal.1,
    (congrArg CShape.Value.toNat keep.1).trans legal.2⟩

end Second

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
