/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.JointCells
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.SuffixNormalization

/-!
# Arithmetic weight in a fixed actual joint readout fiber

The first stream feeds its actual return to the paid inverse. The scoped
second suffix starts from that producer's return, separately for every
first outcome, and preserves the original joint measured tuple.
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

noncomputable section

open Execution Execution.Instrument
open ShortDLP.CompiledMAU.Recycling.Measured
open QuantumFourierTransform.Semiclassical (Bits)
open scoped BigOperators

attribute [local instance] Classical.decEq

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)
  (generator target : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)
  (before : Store (Ctx caller noQuantum m ell (width + 1)) × model.HiddenState)

private abbrev firstStream :=
  Stream.actual caller noQuantum m ell (width + 1) generator modulus environment

private def secondInput
    (left : (firstStream caller noQuantum m ell width generator modulus environment).1) :
    Store (ScopedCtx caller noQuantum m ell (width + 1)) × model.HiddenState :=
  let first := firstStream caller noQuantum m ell width generator modulus environment
  let : Fintype first.1 := first.2.1
  let middle := (first.2.2.record before left).1
  let entered := (Inputs.entered (width := width + 1) middle.1, middle.2)
  ((inverseActual caller noQuantum m ell (width + 1) target modulus environment).record
    entered ()).1

/-- The actual chronological product of both arithmetic weights for one member outcome. -/
def jointWeight
    (outcome : (actual caller noQuantum m ell (width + 1) generator target modulus
      environment).1) : ℝ :=
  firstSuffixWeight caller noQuantum m ell width generator modulus environment (ell + m) 0
      (by omega) before outcome.1 *
    secondSuffixWeight caller noQuantum m ell width modulus environment ell 0 (by simp)
      (secondInput caller noQuantum m ell width generator target modulus environment before
        outcome.1) outcome.2.2

/-- Each real first return gives a normalized second fiber after its own paid inverse. -/
private lemma second_fiber_after_inverse (N : Nat) (positive : 0 < N)
    (fitted : N ≤ 2 ^ (width + 1))
    (modulusValue : (before.1.read (firstModulus caller noQuantum m ell width modulus)).toNat = N)
    (coprime : Nat.Coprime
      (before.1.read (Stream.input caller noQuantum m ell (width + 1) target)).toNat N)
    (left : (firstStream caller noQuantum m ell width generator modulus environment).1)
    (wanted : Bits ell) :
    let stream := secondStreamActual caller noQuantum m ell (width + 1) modulus environment
    letI : Fintype stream.1 := stream.2.1
    (∑ right : stream.1,
      if secondTags caller noQuantum m ell (width + 1) modulus environment ell 0 (by simp)
          right = wanted then
        secondSuffixWeight caller noQuantum m ell width modulus environment ell 0 (by simp)
          (secondInput caller noQuantum m ell width generator target modulus environment before
            left) right else 0) = 1 := by
  let first := firstStream caller noQuantum m ell width generator modulus environment
  let : Fintype first.1 := first.2.1
  let middle := (first.2.2.record before left).1
  let entered := (Inputs.entered (width := width + 1) middle.1, middle.2)
  have enteredRead {shape : CShape} (ref : CInputRef caller shape) :
      entered.1.read (Inputs.input (Stream.input caller noQuantum m ell (width + 1) ref)) =
        before.1.read (Stream.input caller noQuantum m ell (width + 1) ref) :=
    (Inputs.input_entered (width := width + 1) middle.1
      (Stream.input caller noQuantum m ell (width + 1) ref)).trans
      (Stream.program_read caller noQuantum m ell (width + 1) generator modulus
        environment ref before left)
  let liveN := (entered.1.read (secondModulus caller noQuantum m ell width modulus)).toNat
  let targetRead := Inputs.input (width := width + 1)
    (Stream.input caller noQuantum m ell (width + 1) target)
  have liveModulus : liveN = N :=
    (congrArg CShape.Value.toNat (enteredRead modulus)).trans modulusValue
  have liveCoprime : Nat.Coprime (entered.1.read targetRead).toNat liveN := by
    rw [liveModulus, congrArg CShape.Value.toNat (enteredRead target)]
    exact coprime
  have livePositive : 0 < liveN := lt_of_lt_of_eq positive liveModulus.symm
  have liveFitted : liveN ≤ 2 ^ (width + 1) := liveModulus.trans_le fitted
  have retainedModulus := congrArg CShape.Value.toNat
    (inverseActual_modulus caller noQuantum m ell (width + 1) target modulus environment entered)
  have inverseValue := (inverseActual_value caller noQuantum m ell (width + 1) target modulus
    environment entered livePositive liveFitted liveCoprime).2
  exact second_suffix_fiber_weight caller noQuantum m ell width modulus environment
    liveN livePositive liveFitted (ModularMultiplication.unitOfCoprime liveCoprime)⁻¹
    ell 0 (by simp)
    (secondInput caller noQuantum m ell width generator target modulus environment before left)
    retainedModulus inverseValue wanted

/-- Every fixed pair of real readouts has total joint arithmetic weight exactly one. -/
lemma joint_fiber_weight (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1))
    (unit : (ZMod N)ˣ)
    (modulusValue : (before.1.read (firstModulus caller noQuantum m ell width modulus)).toNat = N)
    (baseValue : (before.1.read (firstBase caller noQuantum m ell width generator)).toNat =
      (unit : ZMod N).val)
    (coprime : Nat.Coprime
      (before.1.read (Stream.input caller noQuantum m ell (width + 1) target)).toNat N)
    (wanted : MemberReadouts m ell) :
    let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    (∑ outcome : chosen.1,
      if jointTags caller noQuantum m ell (width + 1) generator target modulus environment
          outcome = wanted then
        jointWeight caller noQuantum m ell width generator target modulus environment
          before outcome else 0) = 1 := by
  let first := firstStream caller noQuantum m ell width generator modulus environment
  let stream := secondStreamActual caller noQuantum m ell (width + 1) modulus environment
  let : Fintype first.1 := first.2.1
  let : Fintype stream.1 := stream.2.1
  let headTag := firstTags caller noQuantum m ell (width + 1) generator modulus environment
    (ell + m) 0 (by omega)
  let tailTag (right : Unit × stream.1) :=
    secondTags caller noQuantum m ell (width + 1) modulus environment ell 0 (by simp) right.2
  let headWeight := firstSuffixWeight caller noQuantum m ell width generator modulus environment
    (ell + m) 0 (by omega) before
  let tailWeight (left : first.1) (right : Unit × stream.1) :=
    secondSuffixWeight caller noQuantum m ell width modulus environment ell 0 (by simp)
      (secondInput caller noQuantum m ell width generator target modulus environment before left)
      right.2
  change (∑ outcome : first.1 × (Unit × stream.1),
      if (headTag outcome.1, tailTag outcome.2) = (wanted.1, wanted.2) then
        headWeight outcome.1 * tailWeight outcome.1 outcome.2 else 0) = 1
  refine (@sum_tagged_pair_weight first.1 (Unit × stream.1) (Bits (ell + m)) (Bits ell)
    first.2.1 (inferInstanceAs (Fintype (Unit × stream.1))) _ _ _
    headTag tailTag headWeight tailWeight wanted.1 wanted.2 ?_).trans ?_
  · intro left
    rw [Fintype.sum_prod_type, Fintype.sum_unique]
    exact second_fiber_after_inverse caller noQuantum m ell width generator target modulus
      environment before N positive fitted modulusValue coprime left wanted.2
  · exact first_suffix_fiber_weight caller noQuantum m ell width generator modulus environment
      N positive fitted unit (ell + m) 0 (by omega) before modulusValue baseValue wanted.1

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
