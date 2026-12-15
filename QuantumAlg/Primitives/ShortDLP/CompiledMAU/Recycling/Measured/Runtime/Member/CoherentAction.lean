/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.CoherentAction.Suffix
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.CoherentAction.Normalization
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Amplitude
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax.Storage.Finite

/-!
# Complex scalar factorization on the actual chronological suffix records

The source kernel follows the real measurement history and encoded word
action. The arithmetic scalar follows every actual returned Store and
hidden state while remaining outside the normalized source kernel.
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

noncomputable section

open Execution Execution.Instrument
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Multiplication.Gidney.Measured
open MAU.Addition.Gidney.Measured.Instruction
open QuantumFourierTransform.Semiclassical (Bits)
open scoped BigOperators

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

private lemma actual_weight_step {ctx : RuntimeCtx .quantum} {bits : Nat}
    (code : Fin bits → Circuit model ctx ctx) (environment : model.Environment)
    (instrument : ∀ index, RecordedInstrument.Packed (code index) environment)
    (scalar : ∀ index, (Store ctx × model.HiddenState) → (instrument index).1 → ℂ)
    (remaining position : Nat) (bounded : position + (remaining + 1) ≤ bits)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) :
    let current : Fin bits := ⟨position, suffix_current_lt bounded⟩
    let head := instrument current
    let : Fintype head.1 := head.2.1
    suffixAmplitudeOf code environment instrument scalar (remaining + 1) position bounded
        before outcome =
      scalar current before outcome.1 *
        suffixAmplitudeOf code environment instrument scalar remaining (position + 1)
          (suffix_tail_fit bounded) (head.2.2.record before outcome.1).1 outcome.2 := rfl

section First

variable (generator : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)

/-- The actual first suffix factors into its full arithmetic amplitude and tagged source kernel. -/
lemma first_suffix_scalar_action (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1))
    (unit : (ZMod N)ˣ) (remaining position : Nat) (bounded : position + remaining ≤ ell + m) :
    let actual := Stream.suffixActual caller noQuantum m ell (width + 1) generator modulus
      environment remaining position bounded
    letI : Fintype actual.1 := actual.2.1
    let ctx := KernelCtx caller noQuantum m ell width
    let wires := context_wires caller noQuantum m ell (width + 1)
    ∀ (before : Store ctx × model.HiddenState) outcome,
      (before.1.read (firstModulus caller noQuantum m ell width modulus)).toNat = N →
      (before.1.read (firstBase caller noQuantum m ell width generator)).toNat =
        (unit : ZMod N).val →
      ∀ (Reference : Register) (source : Fin N) (reference : Reference.Index),
        (referenceLift Reference (actual.2.2.operator before outcome)).applyVec
            (EncodedPower.wordKet ctx (width + 1) wires Reference 0
              (Stream.canonicalWord (width + 1) N fitted source) reference) =
          firstSuffixAmplitude caller noQuantum m ell width generator modulus environment
              remaining position bounded before outcome •
            Stream.sourceExpansion ctx (width + 1) wires N fitted Reference
              (fun target => taggedSuffixKernel caller noQuantum m ell (width + 1) (Fin.castAdd ell)
                N positive unit remaining position bounded before.1
                (firstTags caller noQuantum m ell (width + 1) generator modulus environment
                  remaining position bounded outcome) target source) reference := by
  dsimp only
  intro before outcome modulusValue baseValue Reference source reference
  let valid := firstAdmitted caller noQuantum m ell width generator modulus N unit
  refine suffix_scalar_action_of caller noQuantum m ell width (Fin.castAdd ell)
    (firstStage caller noQuantum m ell (width + 1) generator modulus) environment
    (firstActualStage caller noQuantum m ell (width + 1) generator modulus environment)
    (firstTag caller noQuantum m ell (width + 1) generator modulus environment)
    (fun index => firstStageScalar caller noQuantum m ell width generator modulus index environment)
    (context_wires caller noQuantum m ell (width + 1)) id N positive fitted unit
    (firstSuffixAmplitude caller noQuantum m ell width generator modulus environment)
    (fun _ _ _ _ => rfl)
    (actual_weight_step (firstStage caller noQuantum m ell (width + 1) generator modulus)
      environment
      (firstActualStage caller noQuantum m ell (width + 1) generator modulus environment)
      (fun index => firstStageScalar caller noQuantum m ell width generator modulus index
        environment))
    (taggedSuffixKernel caller noQuantum m ell (width + 1) (Fin.castAdd ell) N positive unit)
    (fun _ _ _ => rfl) (tagged_kernel_step caller noQuantum m ell width (Fin.castAdd ell)
      N positive unit) valid ?_ ?_ ?_ remaining position bounded before outcome
    ⟨modulusValue, baseValue⟩ Reference source reference
  · intro index
    dsimp only
    intro entry label legal
    exact ⟨(congrArg CShape.Value.toNat (Stream.stage_read caller noQuantum m ell (width + 1)
      generator modulus index environment modulus entry label)).trans legal.1,
      (congrArg CShape.Value.toNat (Stream.stage_read caller noQuantum m ell (width + 1)
        generator modulus index environment generator entry label)).trans legal.2⟩
  · intro index
    dsimp only
    intro entry label
    have stored := Stream.stage_store caller noQuantum m ell (width + 1) true
      (firstCell caller noQuantum m ell (width + 1))
      (Stream.input caller noQuantum m ell (width + 1) generator)
      (Stream.input caller noQuantum m ell (width + 1) modulus) index environment entry label
    exact stored.trans (finiteOutput_write (control_qubit caller noQuantum m ell (width + 1))
      (firstCell caller noQuantum m ell (width + 1) index) entry.1 label.2.2)
  · exact fun index => first_normalized_stage_law caller noQuantum m ell width generator modulus
      environment index N positive fitted unit

end First

section Second

variable (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)

private lemma second_suffix_column_law (N : Nat) (positive : 0 < N)
    (fitted : N ≤ 2 ^ (width + 1)) (unit : (ZMod N)ˣ) (remaining position : Nat)
    (bounded : position + remaining ≤ ell) :
    ActualColumnLaw
      (secondSuffixActual caller noQuantum m ell (width + 1) modulus environment
        remaining position bounded) (width + 1) N fitted (context_wires caller noQuantum m ell _)
      (secondAdmitted caller noQuantum m ell width modulus N unit)
      (secondSuffixAmplitude caller noQuantum m ell width modulus environment
        remaining position bounded)
      (fun store outcome => taggedSuffixKernel caller noQuantum m ell (width + 1)
        (Fin.natAdd (ell + m)) N positive unit remaining position bounded
        (scopedProjection caller noQuantum m ell (width + 1) store)
        (secondTags caller noQuantum m ell (width + 1) modulus environment
          remaining position bounded outcome)) :=
  suffix_scalar_action_of caller noQuantum m ell width (Fin.natAdd (ell + m))
    (secondStage caller noQuantum m ell (width + 1) modulus) environment
    (fun index => secondStageActual caller noQuantum m ell (width + 1) modulus index environment)
    (secondTag caller noQuantum m ell (width + 1) modulus environment)
    (fun index => secondStageScalar caller noQuantum m ell width modulus index environment)
    (context_wires caller noQuantum m ell (width + 1))
    (scopedProjection caller noQuantum m ell (width + 1)) N positive fitted unit
    (secondSuffixAmplitude caller noQuantum m ell width modulus environment)
    (fun _ _ _ _ => rfl)
    (actual_weight_step (secondStage caller noQuantum m ell (width + 1) modulus)
      environment
      (fun index => secondStageActual caller noQuantum m ell (width + 1) modulus index environment)
      (fun index => secondStageScalar caller noQuantum m ell width modulus index environment))
    (taggedSuffixKernel caller noQuantum m ell (width + 1) (Fin.natAdd (ell + m)) N positive unit)
    (fun _ _ _ => rfl) (tagged_kernel_step caller noQuantum m ell width (Fin.natAdd (ell + m))
      N positive unit) (secondAdmitted caller noQuantum m ell width modulus N unit)
    (second_stage_admitted caller noQuantum m ell width modulus environment N unit)
    (second_stage_projected_store caller noQuantum m ell width modulus environment)
    (fun index => second_normalized_stage_law caller noQuantum m ell width modulus
      environment index N positive fitted unit) remaining position bounded

/-- The actual scoped suffix factors on the original bank with the paid inverse still live. -/
lemma second_suffix_scalar_action (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1))
    (unit : (ZMod N)ˣ) (remaining position : Nat) (bounded : position + remaining ≤ ell) :
    let actual := secondSuffixActual caller noQuantum m ell (width + 1) modulus environment
      remaining position bounded
    letI : Fintype actual.1 := actual.2.1
    let ctx := KernelCtx caller noQuantum m ell width
    let wires := context_wires caller noQuantum m ell (width + 1)
    ∀ (before : Store (ScopedCtx caller noQuantum m ell (width + 1)) × model.HiddenState) outcome,
      (before.1.read (secondModulus caller noQuantum m ell width modulus)).toNat = N →
      (before.1.read (secondBase caller noQuantum m ell width)).toNat = (unit : ZMod N).val →
      ∀ (Reference : Register) (source : Fin N) (reference : Reference.Index),
        (referenceLift Reference (actual.2.2.operator before outcome)).applyVec
            (EncodedPower.wordKet ctx (width + 1) wires Reference 0
              (Stream.canonicalWord (width + 1) N fitted source) reference) =
          secondSuffixAmplitude caller noQuantum m ell width modulus environment
              remaining position bounded before outcome •
            Stream.sourceExpansion ctx (width + 1) wires N fitted Reference
              (fun target => taggedSuffixKernel caller noQuantum m ell (width + 1)
                (Fin.natAdd (ell + m)) N positive unit remaining position bounded
                (scopedProjection caller noQuantum m ell (width + 1) before.1)
                (secondTags caller noQuantum m ell (width + 1) modulus environment
                  remaining position bounded outcome) target source) reference := by
  intro actual ctx wires before outcome modulusValue baseValue Reference source reference
  have legal : secondAdmitted caller noQuantum m ell width modulus N unit before :=
    ⟨modulusValue, baseValue⟩
  exact actual_column_at
    (second_suffix_column_law caller noQuantum m ell width modulus environment N positive
      fitted unit remaining position bounded) before outcome legal Reference source reference

end Second

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
