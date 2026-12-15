/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.StageResources
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Arithmetic
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Resources

/-! # Tight quantum duration on the supported two-stream runtime member -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

open Execution Execution.Instrument ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Addition.Gidney.Measured.Runtime.Reduction

noncomputable section

/-- The strong arithmetic schedule needs a positive odd modulus strictly inside the native width. -/
def OddModulus (width value : Nat) : Prop :=
  0 < value ∧ value < 2 ^ width ∧ (BitVec.ofNat width value).getLsbD 0 = true

/-- Both original exponent streams contribute their own chronological feedback time. -/
def programOddQuantumTimeBound (m ell width : Nat) : Nat :=
  Stream.suffixOddTime width (ell + m) 0 + Stream.suffixOddTime width ell 0

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

private abbrev Bank := Stage.StageCtx caller noQuantum m ell (width + 1)

variable (generator target : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2)))
  (environment : model.Environment)

private abbrev liveModulus := Stream.input caller noQuantum m ell (width + 1) modulus

private lemma second_actual_time (large : 5 ≤ width + 1)
    (before : Store (Bank caller noQuantum m ell width) × model.HiddenState)
    (legal : OddModulus (width + 1)
      (before.1.read (liveModulus caller noQuantum m ell width modulus)).toNat) :
    let stream := secondStreamActual caller noQuantum m ell (width + 1) modulus environment
    let chosen := secondActual caller noQuantum m ell (width + 1) target modulus environment
    letI : Fintype stream.1 := stream.2.1
    let : Fintype chosen.1 := chosen.2.1
    ∀ label : stream.1,
      chosen.2.2.operator before (((), label) : chosen.1) ≠ 0 →
      (second caller noQuantum m ell (width + 1) target modulus).quantumTime
        (chosen.2.2.record before (((), label) : chosen.1)).2 ≤
          Stream.suffixOddTime (width + 1) ell 0 := by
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
  have time := (paid.resolve_left (fun zero => nonzero (nonempty.trans zero))).2.1
  have actualPath := secondActual_path caller noQuantum m ell (width + 1) target modulus
    environment before label
  rw [actualPath]
  change (prepareInverse caller noQuantum m ell (width + 1) target modulus).quantumTime
      produced.2 +
    (secondStream caller noQuantum m ell (width + 1) modulus).quantumTime _ ≤ _
  have inverseZero : (prepareInverse caller noQuantum m ell (width + 1) target modulus).quantumTime
      produced.2 = 0 :=
    Inputs.body_quantumDepth (Stream.input caller noQuantum m ell (width + 1) target) modulusInput
      produced.2
  rw [inverseZero, Nat.zero_add]
  exact time

private lemma member_actual_time (large : 5 ≤ width + 1)
    (before : Store (Bank caller noQuantum m ell width) × model.HiddenState)
    (legal : OddModulus (width + 1)
      (before.1.read (liveModulus caller noQuantum m ell width modulus)).toNat) :
    let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
    let : Fintype chosen.1 := chosen.2.1
    ∀ outcome, chosen.2.2.operator before outcome ≠ 0 →
      (program caller noQuantum m ell (width + 1) generator target modulus).quantumTime
        (chosen.2.2.record before outcome).2 ≤ programOddQuantumTimeBound m ell (width + 1) := by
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
  have rightBound := second_actual_time caller noQuantum m ell width target modulus environment
    large middle.1 secondDomain right (fun zero => nonzero (split.trans (by rw [zero, zero_mul])))
  have firstTime := (leftBounds.resolve_left firstNonzero).2.1
  have path := congrArg Prod.snd (actual_record caller noQuantum m ell (width + 1) generator target
    modulus environment before left ((), right))
  let code := program caller noQuantum m ell (width + 1) generator target modulus
  exact (congrArg code.quantumTime path).trans_le (Nat.add_le_add firstTime rightBound)

/-- A positive full Store/History block carries the tight time of its authentic path. -/
lemma supported_block_odd_quantumTime (large : 5 ≤ width + 1)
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
    (program caller noQuantum m ell (width + 1) generator target modulus).quantumTime result.2.2.2 ≤
      programOddQuantumTimeBound m ell (width + 1) := by
  let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
  let : Fintype chosen.1 := chosen.2.1
  obtain ⟨original, outcome, inputPositive, nonzero, same⟩ :=
    Capacity.capacity_supported_record environment chosen.2.2 Reference initial result positive
  have resource := member_actual_time caller noQuantum m ell width generator target modulus
    environment large (original.1, original.2.1) (admitted original inputPositive) outcome nonzero
  have path := congrArg (fun entry => entry.2.2.2) same
  dsimp only [sourceFullRetainedRecord] at path
  rw [← path]
  exact resource

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
