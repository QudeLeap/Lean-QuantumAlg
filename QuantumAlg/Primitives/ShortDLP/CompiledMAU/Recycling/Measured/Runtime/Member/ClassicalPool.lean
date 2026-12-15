/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.StageResources
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.ClassicalPool
import all QuantumAlg.Components.Classical.Modular.Reduce.Native.Resources
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Resources

/-! # Paid classical coordinates of both real streams and their inverse preparation -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

open Execution Execution.Instrument
open ClassicalRoutines.Modular ClassicalRoutines.NumberTheory.Checked
open MAU.Addition.Gidney.Measured.Runtime.Reduction

noncomputable section

private def inversePreparationBudget (width : Nat) : ResourcePool model :=
  ResourcePool.ofList (Reduce.Native.reductionEvents model width width) +
    Native.Shared.checkedInverseEnvelope model width

/-- The complete measured member pays the original first and inverse streams and actual setup. -/
def programClassicalBudget (m ell width : Nat) : ResourcePool model :=
  Stream.suffixClassicalBudget width (ell + m) (ell + m) 0 +
    (inversePreparationBudget width + Stream.suffixClassicalBudget width ell ell 0)

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

private abbrev Bank := Stage.StageCtx caller noQuantum m ell (width + 1)

variable (generator target : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2)))
  (environment : model.Environment)

private lemma inversePreparation_classicalLedger
    (path : (prepareInverse caller noQuantum m ell (width + 1) target modulus).Path) :
    classicalLedger
      ((prepareInverse caller noQuantum m ell (width + 1) target modulus).eventTrace path) ≤
        inversePreparationBudget (width + 1) := by
  let inputTarget := Stream.input caller noQuantum m ell (width + 1) target
  let inputModulus := Stream.input caller noQuantum m ell (width + 1) modulus
  let reduced := Inputs.canonical (ctx := Bank caller noQuantum m ell width) (width := width + 1)
  let coefficient := Inputs.canonicalRead (ctx := Bank caller noQuantum m ell width)
    (width := width + 1)
  let status := Inputs.status (ctx := Bank caller noQuantum m ell width) (width := width + 1)
  let inverse := Inputs.inverse (ctx := Bank caller noQuantum m ell width) (width := width + 1)
  let first := Reduce.Native.reduceWord (model := model)
    (Inputs.input inputTarget) (Inputs.input inputModulus) reduced
  let second := Native.Shared.withCheckedInverse (model := model)
    coefficient (Inputs.input inputModulus) status inverse
  have firstBound := Reduce.Native.reduceWord_resourcePool
    (model := model) (Inputs.input inputTarget) (Inputs.input inputModulus) reduced path.1
  have secondBound := Native.Shared.withCheckedInverse_pool_le
    (model := model) (Inputs.input inputModulus) coefficient status inverse path.2
  change classicalLedger (first.eventTrace path.1 ++ second.eventTrace path.2) ≤ _
  rw [classicalLedger_append]
  exact add_le_add (classicalLedger_le_pool _ _ firstBound.le)
    (classicalLedger_le_pool _ _ secondBound)

private lemma secondStream_classicalLedger :
    let chosen := secondStreamActual caller noQuantum m ell (width + 1) modulus environment
    let code := secondStream caller noQuantum m ell (width + 1) modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, classicalLedger (code.eventTrace
      (chosen.2.2.record original outcome).2) ≤
        Stream.suffixClassicalBudget (width + 1) ell ell 0 :=
  Stream.suffix_classicalLedger_of (width + 1)
    (secondStage caller noQuantum m ell (width + 1) modulus) environment
    (fun index => secondStageActual caller noQuantum m ell (width + 1) modulus index environment)
    (fun index => Stage.inverse_classicalLedger_le caller noQuantum m ell width true
      (secondCell caller noQuantum m ell (width + 1))
      (inverseRead caller noQuantum m ell (width + 1))
      (Inputs.input (Stream.input caller noQuantum m ell (width + 1) modulus)) index environment)
    ell 0 (by omega)

private lemma secondActual_classicalLedger
    (before : Store (Bank caller noQuantum m ell width) × model.HiddenState) :
    let stream := secondStreamActual caller noQuantum m ell (width + 1) modulus environment
    let chosen := secondActual caller noQuantum m ell (width + 1) target modulus environment
    letI : Fintype stream.1 := stream.2.1
    letI : Fintype chosen.1 := chosen.2.1
    ∀ label : stream.1, classicalLedger
      ((second caller noQuantum m ell (width + 1) target modulus).eventTrace
        (chosen.2.2.record before (((), label) : chosen.1)).2) ≤
          inversePreparationBudget (width + 1) +
            Stream.suffixClassicalBudget (width + 1) ell ell 0 := by
  dsimp only
  intro label
  let input := Stream.input caller noQuantum m ell (width + 1) modulus
  let leading := Inputs.record (Stream.input caller noQuantum m ell (width + 1) target)
    input environment (Inputs.entered (width := width + 1) before.1, before.2)
  let code := prepareInverse caller noQuantum m ell (width + 1) target modulus
  rw [secondActual_path]
  change classicalLedger (code.eventTrace leading.2 ++
    (secondStream caller noQuantum m ell (width + 1) modulus).eventTrace _) ≤ _
  rw [classicalLedger_append]
  exact add_le_add (inversePreparation_classicalLedger caller noQuantum m ell width target modulus
    leading.2) (secondStream_classicalLedger caller noQuantum m ell width modulus environment
      leading.1 label)

/-- The actual paid two-stream member carries its finite per-coordinate classical allowance. -/
lemma program_classicalLedger_le
    (before : Store (Bank caller noQuantum m ell width) × model.HiddenState) :
    let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ outcome, classicalLedger
      ((program caller noQuantum m ell (width + 1) generator target modulus).eventTrace
        (chosen.2.2.record before outcome).2) ≤ programClassicalBudget m ell (width + 1) := by
  dsimp only
  let first := Stream.actual caller noQuantum m ell (width + 1) generator modulus environment
  let stream := secondStreamActual caller noQuantum m ell (width + 1) modulus environment
  let : Fintype first.1 := first.2.1
  let : Fintype stream.1 := stream.2.1
  change ∀ outcome : first.1 × (Unit × stream.1), _
  rintro ⟨left, ⟨⟨⟩, right⟩⟩
  let middle := first.2.2.record before left
  have head := Stream.program_classicalLedger_le caller noQuantum m ell (width + 1)
    generator modulus environment before left
  have tail := secondActual_classicalLedger caller noQuantum m ell width target modulus
    environment middle.1 right
  have path := congrArg Prod.snd (actual_record caller noQuantum m ell (width + 1) generator
    target modulus environment before left ((), right))
  let complete := program caller noQuantum m ell (width + 1) generator target modulus
  let tailCode := second caller noQuantum m ell (width + 1) target modulus
  let tailActual := secondActual caller noQuantum m ell (width + 1) target modulus environment
  let : Fintype tailActual.1 := tailActual.2.1
  let tailRecord := tailActual.2.2.record middle.1 ((), right)
  let ledger := fun selected : complete.Path => classicalLedger (complete.eventTrace selected)
  refine (congrArg ledger path).trans_le ?_
  change classicalLedger ((Stream.program caller noQuantum m ell (width + 1)
    generator modulus).eventTrace middle.2 ++ tailCode.eventTrace tailRecord.2) ≤ _
  rw [classicalLedger_append]
  exact add_le_add head tail

/-- Every positive full Store/History block has the same paid classical coordinate bound. -/
lemma supported_block_classicalLedger_le (Reference : Register) {History : Type} [Fintype History]
    (initial : State (Bank caller noQuantum m ell width) Reference (model.HiddenState × History))
    (result : Store (Bank caller noQuantum m ell width) × (model.HiddenState × (History ×
      (program caller noQuantum m ell (width + 1) generator target modulus).Path)))
    (positive : 0 < ((Circuit.execute
      (program caller noQuantum m ell (width + 1) generator target modulus)
      environment Reference initial).block result).mass) :
    let code := program caller noQuantum m ell (width + 1) generator target modulus
    classicalLedger (code.eventTrace result.2.2.2) ≤ programClassicalBudget m ell (width + 1) := by
  dsimp only
  let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
  let : Fintype chosen.1 := chosen.2.1
  obtain ⟨original, outcome, _, _, same⟩ :=
    Capacity.capacity_supported_record environment chosen.2.2 Reference initial result positive
  have resource := program_classicalLedger_le caller noQuantum m ell width generator target modulus
    environment (original.1, original.2.1) outcome
  have path := congrArg (fun entry => entry.2.2.2) same
  dsimp only [sourceFullRetainedRecord] at path
  rw [← path]
  exact resource

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
