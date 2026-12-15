/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation.Coherence
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Good

/-!
# The counted source event supplies the actual paid recovery inputs

Support agreement binds the sampled base and early tag to the original
trimmed draw. The retained phase and same modulus flow into the exact
fourteen-cell reconstruction.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound

open Execution ClassicalRoutines
open CapacityObservation

noncomputable section

private lemma lift_pair {width : Nat} {ctx : RuntimeCtx .quantum} {left right : CShape}
    (first : CInputRef ctx left) (second : CInputRef ctx right) :
    liftInput ctx width (.product first second) =
      .product (liftInput ctx width first) (liftInput ctx width second) :=
  MeasurementCells.liftInput_product 2 _ _ _

/-- A counted actual source observation produces the exact native recovery admission facts. -/
lemma measured_good_admission {N extra : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N) (ctx : RuntimeCtx .quantum)
    (modulus : CInputRef ctx (.unsignedWord (extra + modulusBits N + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape (extra + modulusBits N)))
    (parameter : CWriteRef ctx (ParameterShape (extra + modulusBits N)))
    (store : Store (post ctx (extra + modulusBits N)))
    (coherent : Coherent (Probability.Input.ofSemiprimeModel declared) extra
      (store.read (liftInput ctx (extra + modulusBits N) (dataInput modulus sample parameter))))
    (good : CapacityQuery.goodOutcome declared (CapacityObservation.sourceRead extra ctx
      (FirstAccepted.cellRead sample) store)) :
    GoodRecoveryInput declared (liftInput ctx (extra + modulusBits N) modulus)
      (liftInput ctx (extra + modulusBits N) (FirstAccepted.cellRead parameter))
      (FirstAccepted.cellRead (phaseRef ctx (extra + modulusBits N))) store := by
  let width := extra + modulusBits N
  let input := Probability.Input.ofSemiprimeModel declared
  let actualModulus := liftInput ctx width modulus
  let actualParameter := liftInput ctx width (FirstAccepted.cellRead parameter)
  let actualPhase := FirstAccepted.cellRead (phaseRef ctx width)
  let actualSample := liftInput ctx width (FirstAccepted.cellRead sample)
  let sampleWord := (Sampler.Capacity.split extra (modulusBits N) residueProposalCount
    (Runtime.sampleRead (store.read actualSample))).2
  unfold dataInput at coherent
  rw [lift_pair, lift_pair] at coherent
  change (store.read actualModulus).toNat = N ∧
    (store.read actualParameter).first.toNat = (parameterValue input sampleWord).first.toNat ∧
    (store.read actualParameter).second.first.toBool =
      (parameterValue input sampleWord).second.first.toBool ∧ _ at coherent
  obtain ⟨unit, counted, parameterEq, recoverable⟩ := good
  change parameterValue input sampleWord = Probability.unitParameter input unit at parameterEq
  change OrderFinding.ShorSourceJoint.NativeRecoverableOutcome unit (orderOf unit)
    (Runtime.phaseRead (store.read actualPhase)) at recoverable
  have base : (store.read actualParameter).first.toNat = Probability.sampledBase unit :=
    coherent.2.1.trans (congrArg (fun value => value.first.toNat) parameterEq)
  have noEarly : (store.read actualParameter).second.first.toBool = false :=
    coherent.2.2.1.trans (congrArg (fun value => value.second.first.toBool) parameterEq)
  have measured : store.read actualPhase =
      .bits (Runtime.phaseRead (store.read actualPhase)) := by
    cases store.read actualPhase
    rfl
  exact ⟨coherent.1, noEarly, unit, _, counted, base, measured, recoverable⟩

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound
