/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Source
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Program.Space
import all QuantumAlg.Components.Classical.Model.BitWord.Random.Space
import all QuantumAlg.Core.Execution.Trace.Composition

/-! # Simultaneous space of the actual borrowed-modulus RSA source -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime.Source

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShorStyle.Canonical.Sampler

noncomputable section

variable {ctx : RuntimeCtx .quantum} (N : Nat)
  (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
  (sample : CInputRef ctx (.bits (residueSamplingBits N)))
  (output : CWriteRef ctx (ParameterShape N))

private abbrev sourceWidth := ShorStyle.Canonical.modulusBits

private abbrev loader := BitWord.instruction (execution := Model) (loadOp N modulus)

private lemma body_resident_le (path : (body N modulus sample output).Path) :
    (body N modulus sample output).peakResidentSpace path ≤
      (Layout.context ctx (sourceWidth N)).residentSpace +
        NumberTheory.GCD.lexicalAdditionalSpace .quantum (sourceWidth N + 1) := by
  let readModulus := loader N modulus
  let scan := borrowedScan N sample
  let decision := decideParameter N output
  let selected : ((readModulus.seq scan).seq decision).Path := path
  have readPeak : readModulus.peakResidentSpace path.1.1 =
      (Layout.context ctx (sourceWidth N)).residentSpace :=
    Circuit.peakResidentSpace_classical _ path.1.1
  have scanBound := Proposal.proposalScan_resident_le (model := Model)
    (Layout.underRead sample (sourceWidth N)) (Layout.shared ctx (sourceWidth N))
    (Layout.scratch ctx (sourceWidth N)) path.1.2
  have decisionBound := Decision.decision_resident_le (model := Model)
    (Layout.shared ctx (sourceWidth N)) (Layout.scratch ctx (sourceWidth N))
    (Layout.gcdResultCell ctx (sourceWidth N)) (Layout.underWrite output (sourceWidth N)) path.2
  have first := (Circuit.peakResidentSpace_seq readModulus scan selected.1).le.trans
    (SpacePool.max_le readPeak.le scanBound)
  refine (Circuit.peakResidentSpace_seq (readModulus.seq scan) decision selected).le.trans ?_
  exact SpacePool.max_le (first.trans (fun axis => Nat.le_add_right _ _)) decisionBound

private lemma body_auxiliary_le (path : (body N modulus sample output).Path) :
    (body N modulus sample output).peakAuxiliarySpace path ≤
      (Layout.context ctx (sourceWidth N)).auxiliarySpace +
        NumberTheory.GCD.lexicalAdditionalSpace .quantum (sourceWidth N + 1) := by
  let readModulus := loader N modulus
  let scan := borrowedScan N sample
  let decision := decideParameter N output
  let selected : ((readModulus.seq scan).seq decision).Path := path
  have readPeak : readModulus.peakAuxiliarySpace path.1.1 =
      (Layout.context ctx (sourceWidth N)).auxiliarySpace :=
    Circuit.peakAuxiliarySpace_classical _ path.1.1
  have scanBound := Proposal.proposalScan_auxiliary_le (model := Model)
    (Layout.underRead sample (sourceWidth N)) (Layout.shared ctx (sourceWidth N))
    (Layout.scratch ctx (sourceWidth N)) path.1.2
  have decisionBound := Decision.decision_auxiliary_le (model := Model)
    (Layout.shared ctx (sourceWidth N)) (Layout.scratch ctx (sourceWidth N))
    (Layout.gcdResultCell ctx (sourceWidth N)) (Layout.underWrite output (sourceWidth N)) path.2
  have first := (Circuit.peakAuxiliarySpace_seq readModulus scan selected.1).le.trans
    (SpacePool.max_le readPeak.le scanBound)
  refine (Circuit.peakAuxiliarySpace_seq (readModulus.seq scan) decision selected).le.trans ?_
  exact SpacePool.max_le (first.trans (fun axis => Nat.le_add_right _ _)) decisionBound

/-- A paid resize uses the original sampler workspace and leaves its resident allowance intact. -/
lemma draw_resident_le (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (path : (draw N modulus output destination).Path) :
    (draw N modulus output destination).peakResidentSpace path ≤
      ctx.residentSpace + Program.additionalSpace .quantum (sourceWidth N) := by
  let inner := body N modulus (FirstAccepted.cellRead destination) output
  let random := PackedSample.draw (model := Model) N destination
  let sampler := Program.scopes (model := Model) ctx (sourceWidth N) inner
  let selected : (random.seq sampler).Path := path
  refine (Circuit.peakResidentSpace_seq random sampler selected).le.trans ?_
  exact SpacePool.max_le
    ((BitWord.Random.randomCode_peakResidentSpace (execution := Model) destination path.1).le.trans
      (fun axis => Nat.le_add_right _ _))
    ((Program.samplerScopes_resident_le (sourceWidth N) inner path.2 _
      (fun axis => Nat.le_add_right _ _) (body_resident_le N modulus _ output path.2)).trans_eq
        (Program.resident_budget (ctx := ctx) (sourceWidth N)))

/-- The paid draw retains exactly the original lexical space allowance on the auxiliary axis. -/
lemma draw_auxiliary_le (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (path : (draw N modulus output destination).Path) :
    (draw N modulus output destination).peakAuxiliarySpace path ≤
      ctx.auxiliarySpace + Program.additionalSpace .quantum (sourceWidth N) := by
  let inner := body N modulus (FirstAccepted.cellRead destination) output
  let random := PackedSample.draw (model := Model) N destination
  let sampler := Program.scopes (model := Model) ctx (sourceWidth N) inner
  let selected : (random.seq sampler).Path := path
  refine (Circuit.peakAuxiliarySpace_seq random sampler selected).le.trans ?_
  exact SpacePool.max_le
    ((BitWord.Random.randomCode_peakAuxiliarySpace (execution := Model) destination
      path.1).le.trans (fun axis => Nat.le_add_right _ _))
    ((Program.samplerScopes_auxiliary_le (sourceWidth N) inner path.2 _
      (fun axis => Nat.le_add_right _ _) (body_auxiliary_le N modulus _ output path.2)).trans_eq
        (Program.auxiliary_budget (ctx := ctx) (sourceWidth N)))

end

end QuantumAlg.Factoring.RSA.Measured.Runtime.Source
