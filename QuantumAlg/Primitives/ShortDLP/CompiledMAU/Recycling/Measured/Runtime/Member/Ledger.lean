/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.OddTime
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Arithmetic
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Resources
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Prepared.Resources
import all QuantumAlg.Components.Classical.Modular.Reduce.Native.Resources

/-! # Actual quantum event ledger on the supported two-stream member -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

open Execution Execution.Instrument ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Addition.Gidney.Measured.Runtime.Reduction

noncomputable section

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

private abbrev Bank := Stage.StageCtx caller noQuantum m ell (width + 1)

variable (generator target : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2)))
  (environment : model.Environment)

private abbrev liveModulus := Stream.input caller noQuantum m ell (width + 1) modulus

-- The inverse preparation passes the paid reduction and inverse operations unchanged.
private lemma inverse_quantumEvents
    (path : (prepareInverse caller noQuantum m ell (width + 1) target modulus).Path) :
    let code := prepareInverse caller noQuantum m ell (width + 1) target modulus
    quantumEvents (code.eventTrace path) = [] := by
  let inputTarget := Stream.input caller noQuantum m ell (width + 1) target
  let inputModulus := liveModulus caller noQuantum m ell width modulus
  let reduced := Inputs.canonical (ctx := Bank caller noQuantum m ell width) (width := width + 1)
  let coefficient := Inputs.canonicalRead (ctx := Bank caller noQuantum m ell width)
    (width := width + 1)
  let status := Inputs.status (ctx := Bank caller noQuantum m ell width) (width := width + 1)
  let inverse := Inputs.inverse (ctx := Bank caller noQuantum m ell width) (width := width + 1)
  let first := ClassicalRoutines.Modular.Reduce.Native.reduceWord (model := model)
    (Inputs.input inputTarget) (Inputs.input inputModulus) reduced
  let second := ClassicalRoutines.NumberTheory.Checked.Native.Shared.withCheckedInverse
    (model := model) coefficient (Inputs.input inputModulus) status inverse
  change quantumEvents (first.eventTrace path.1 ++ second.eventTrace path.2) = []
  rw [quantumEvents_append, ClassicalRoutines.Modular.Reduce.Native.reduceWord_eventTrace,
    MAU.Multiplication.Gidney.Measured.Runtime.Prepared.producer_quantumEvents]
  rfl

/-- The independent native pool preserves both original feedback schedules. -/
def programOddQuantumPool (m ell width : Nat) : ResourcePool model :=
  Stream.suffixOddPool width (ell + m) 0 + Stream.suffixOddPool width ell 0

private lemma second_actual_pool (large : 5 ≤ width + 1)
    (before : Store (Bank caller noQuantum m ell width) × model.HiddenState)
    (legal : OddModulus (width + 1)
      (before.1.read (liveModulus caller noQuantum m ell width modulus)).toNat) :
    let stream := secondStreamActual caller noQuantum m ell (width + 1) modulus environment
    let chosen := secondActual caller noQuantum m ell (width + 1) target modulus environment
    letI : Fintype stream.1 := stream.2.1
    let : Fintype chosen.1 := chosen.2.1
    ∀ label : stream.1,
      chosen.2.2.operator before (((), label) : chosen.1) ≠ 0 →
      let code := second caller noQuantum m ell (width + 1) target modulus
      let path := (chosen.2.2.record before (((), label) : chosen.1)).2
      ResourcePool.ofList (quantumEvents (code.eventTrace path)) ≤
        Stream.suffixOddPool (width + 1) ell 0 := by
  dsimp only
  intro label nonzero
  let entered := (Inputs.entered (width := width + 1) before.1, before.2)
  let modulusInput := liveModulus caller noQuantum m ell width modulus
  let produced := Inputs.record (Stream.input caller noQuantum m ell (width + 1) target)
    modulusInput environment entered
  have unchanged : (produced.1.1.read (Inputs.input modulusInput)).toNat =
      (before.1.read modulusInput).toNat :=
    congrArg CShape.Value.toNat
      ((inverseActual_modulus caller noQuantum m ell (width + 1) target modulus environment
        entered).trans (Inputs.input_entered (width := width + 1) before.1 modulusInput))
  have domain : OddModulus (width + 1) (produced.1.1.read (Inputs.input modulusInput)).toNat :=
    unchanged.symm ▸ legal
  have paid := second_suffix_odd caller noQuantum m ell width modulus environment large ell 0
    (by simp) produced.1.1 domain.1 domain.2.1 domain.2.2 produced.1.2 label
  have nonempty := secondActual_operator caller noQuantum m ell (width + 1) target modulus
    environment before label
  have bounds := paid.resolve_left (fun zero => nonzero (nonempty.trans zero))
  have actualPath := secondActual_path caller noQuantum m ell (width + 1) target modulus
    environment before label
  rw [actualPath]
  let leading := prepareInverse caller noQuantum m ell (width + 1) target modulus
  let streamCode := secondStream caller noQuantum m ell (width + 1) modulus
  change ResourcePool.ofList (quantumEvents (leading.eventTrace produced.2 ++
    streamCode.eventTrace _)) ≤ _
  have noInverseEvents : quantumEvents (leading.eventTrace produced.2) = [] :=
    inverse_quantumEvents caller noQuantum m ell width target modulus produced.2
  rw [quantumEvents_append, noInverseEvents, List.nil_append]
  exact bounds.1

private lemma member_actual_pool (large : 5 ≤ width + 1)
    (before : Store (Bank caller noQuantum m ell width) × model.HiddenState)
    (legal : OddModulus (width + 1)
      (before.1.read (liveModulus caller noQuantum m ell width modulus)).toNat) :
    let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
    let : Fintype chosen.1 := chosen.2.1
    ∀ outcome, chosen.2.2.operator before outcome ≠ 0 →
      let code := program caller noQuantum m ell (width + 1) generator target modulus
      let path := (chosen.2.2.record before outcome).2
      ResourcePool.ofList (quantumEvents (code.eventTrace path)) ≤
        programOddQuantumPool m ell (width + 1) := by
  dsimp only
  let first := Stream.actual caller noQuantum m ell (width + 1) generator modulus environment
  let stream := secondStreamActual caller noQuantum m ell (width + 1) modulus environment
  let : Fintype first.1 := first.2.1
  let : Fintype stream.1 := stream.2.1
  change ∀ outcome : first.1 × (Unit × stream.1), _
  rintro ⟨left, ⟨⟨⟩, right⟩⟩ nonzero
  let middle := first.2.2.record before left
  have firstRead := Stream.program_read caller noQuantum m ell (width + 1) generator
    modulus environment modulus before left
  have secondDomain : OddModulus (width + 1)
      (middle.1.1.read (liveModulus caller noQuantum m ell width modulus)).toNat :=
    (congrArg CShape.Value.toNat firstRead).symm ▸ legal
  have split := actual_operator caller noQuantum m ell (width + 1) generator target
    modulus environment before left ((), right)
  have firstNonzero : first.2.2.operator before left ≠ 0 := by
    intro zero
    exact nonzero (split.trans (by rw [zero, mul_zero]))
  have leftBounds := Stream.suffix_odd_bounds caller noQuantum m ell (width + 1) generator modulus
    environment large (ell + m) 0 (by simp) before.1 legal.1 legal.2.1 legal.2.2 before.2 left
  have rightBound := second_actual_pool caller noQuantum m ell width target modulus environment
    large middle.1 secondDomain right (fun zero => nonzero (split.trans (by rw [zero, zero_mul])))
  have firstBounds := leftBounds.resolve_left firstNonzero
  have path := congrArg Prod.snd (actual_record caller noQuantum m ell (width + 1) generator target
    modulus environment before left ((), right))
  let complete := program caller noQuantum m ell (width + 1) generator target modulus
  let tail := second caller noQuantum m ell (width + 1) target modulus
  let tailActual := secondActual caller noQuantum m ell (width + 1) target modulus environment
  let : Fintype tailActual.1 := tailActual.2.1
  let tailRecord := tailActual.2.2.record middle.1 ((), right)
  let ledger := fun selected : complete.Path =>
    ResourcePool.ofList (quantumEvents (complete.eventTrace selected))
  refine (congrArg ledger path).trans_le ?_
  change ResourcePool.ofList (quantumEvents
    ((Stream.program caller noQuantum m ell (width + 1) generator modulus).eventTrace middle.2 ++
      tail.eventTrace tailRecord.2)) ≤ _
  rw [quantumEvents_append, ResourcePool.ofList_append]
  exact add_le_add firstBounds.1 rightBound

/-- A positive full Store/History block carries the quantum ledger of its path. -/
lemma supported_block_odd_quantumPool (large : 5 ≤ width + 1)
    (Reference : Register) {History : Type} [Fintype History]
    (initial : State (Bank caller noQuantum m ell width) Reference (model.HiddenState × History))
    (admitted : ∀ entry, 0 < (initial.block entry).mass →
      OddModulus (width + 1)
        (entry.1.read (liveModulus caller noQuantum m ell width modulus)).toNat)
    (result : Store (Bank caller noQuantum m ell width) × (model.HiddenState × (History ×
      (program caller noQuantum m ell (width + 1) generator target modulus).Path)))
    (positive : 0 < ((Circuit.execute
      (program caller noQuantum m ell (width + 1) generator target modulus)
      environment Reference initial).block result).mass) :
    let code := program caller noQuantum m ell (width + 1) generator target modulus
    ResourcePool.ofList (quantumEvents (code.eventTrace result.2.2.2)) ≤
      programOddQuantumPool m ell (width + 1) := by
  let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
  let : Fintype chosen.1 := chosen.2.1
  obtain ⟨original, outcome, inputPositive, nonzero, same⟩ :=
    Capacity.capacity_supported_record environment chosen.2.2 Reference initial result positive
  have resource := member_actual_pool caller noQuantum m ell width generator target modulus
    environment large (original.1, original.2.1) (admitted original inputPositive) outcome nonzero
  have path := congrArg (fun entry => entry.2.2.2) same
  dsimp only [sourceFullRetainedRecord] at path
  rw [← path]
  exact resource

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
