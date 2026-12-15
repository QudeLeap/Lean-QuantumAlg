/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Initialization
import all QuantumAlg.Core.Execution.Circuit.Support.Path

/-! # Supported durations and seeded state of the same execution -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured

noncomputable section

variable {Reference : Register}

private def SupportedTime {pre post : RuntimeCtx .quantum} {History : Type} [Fintype History]
    (code : Circuit Model pre post) (env : Model.Environment)
    (incoming : State pre Reference (Model.HiddenState × History)) (limit : Nat) : Prop :=
  ∀ result : Store post × (Model.HiddenState × (History × code.Path)),
    0 < ((code.execute env Reference incoming).block result).mass →
      code.quantumTime result.2.2.2 ≤ limit

private lemma SupportedTime.seq {pre mid post : RuntimeCtx .quantum}
    {History : Type} [Fintype History] (env : Model.Environment)
    (first : Circuit Model pre mid) (last : Circuit Model mid post)
    (incoming : State pre Reference (Model.HiddenState × History)) {left right : Nat}
    (firstBound : SupportedTime first env incoming left)
    (lastBound : SupportedTime last env (first.execute env Reference incoming) right) :
    SupportedTime (first.seq last) env incoming (left + right) := by
  intro result positive
  obtain ⟨⟨before, beforePositive, firstPath⟩, after, afterPositive, lastPath⟩ :=
    Circuit.seq_path_support env first last incoming result positive
  let selected : (first.seq last).Path := result.2.2.2
  have onFirst : first.quantumTime selected.1 ≤ left :=
    firstPath ▸ firstBound before beforePositive
  have onLast : last.quantumTime selected.2 ≤ right :=
    lastPath ▸ lastBound after afterPositive
  exact (Circuit.quantumTime_seq first last selected.1 selected.2).trans_le
    (Nat.add_le_add onFirst onLast)

private lemma SupportedTime.ofBound {pre post : RuntimeCtx .quantum}
    {History : Type} [Fintype History] (env : Model.Environment)
    (code : Circuit Model pre post) (incoming : State pre Reference (Model.HiddenState × History))
    {limit : Nat} (fit : ∀ path, code.quantumTime path ≤ limit) :
    SupportedTime code env incoming limit :=
  fun result _ => fit result.2.2.2

private lemma SupportedTime.rebound {pre post : RuntimeCtx .quantum}
    {History : Type} [Fintype History] (env : Model.Environment) (code : Circuit Model pre post)
    (incoming : State pre Reference (Model.HiddenState × History)) {left right : Nat}
    (fit : SupportedTime code env incoming left) (same : left = right) :
    SupportedTime code env incoming right :=
  same ▸ fit

private lemma SupportedTime.forRange {ctx : RuntimeCtx .quantum} {History : Type} [Fintype History]
    (env : Model.Environment)
    (invariant : ∀ {H : Type} [Fintype H], State ctx Reference (Model.HiddenState × H) → Prop)
    (count : Nat) (body : Fin count → Circuit Model ctx ctx) (bound : Nat)
    (preserve : ∀ index {H : Type} [Fintype H] initial, invariant (H := H) initial →
      invariant ((body index).execute env Reference initial))
    (step : ∀ index {H : Type} [Fintype H] initial, invariant (H := H) initial →
      SupportedTime (body index) env initial bound)
    (incoming : State ctx Reference (Model.HiddenState × History)) (ready : invariant incoming) :
    SupportedTime (Circuit.forRange count body) env incoming (count * bound) :=
  Circuit.forRange_supported_quantumTime_le env (@invariant) count body bound
    (@preserve) (@step) incoming ready

private lemma SupportedTime.four {pre mid post : RuntimeCtx .quantum}
    {History : Type} [Fintype History] (env : Model.Environment)
    (opening : Circuit Model pre mid) (first later : Circuit Model mid mid)
    (selection : Circuit Model mid post)
    (incoming : State pre Reference (Model.HiddenState × History))
    (left right limit : Nat) (openingBound : ∀ path, opening.quantumTime path ≤ 1)
    (firstBound : SupportedTime first env (opening.execute env Reference incoming) left)
    (laterBound : SupportedTime later env
      (first.execute env Reference (opening.execute env Reference incoming)) right)
    (selectionBound : ∀ path, selection.quantumTime path ≤ 0)
    (addition : 1 + (left + (right + 0)) = limit) :
    SupportedTime (opening.seq (first.seq (later.seq selection))) env incoming limit := by
  let opened := opening.execute env Reference incoming
  let initial := first.execute env Reference opened
  let sampled := later.execute env Reference initial
  have last := SupportedTime.ofBound env selection sampled selectionBound
  have final := SupportedTime.seq env later selection initial laterBound last
  have measured := SupportedTime.seq env first (later.seq selection) opened firstBound final
  have start := SupportedTime.ofBound env opening incoming openingBound
  have complete := SupportedTime.seq env opening (first.seq (later.seq selection))
    incoming start measured
  exact SupportedTime.rebound env _ incoming complete addition

private def RunReady {ctx : RuntimeCtx .quantum} {History : Type} [Fintype History]
    (seed : ctx.register.Index) (property : Store ctx → Prop)
    (state : State ctx Reference (Model.HiddenState × History)) : Prop :=
  BasisSeeded.Holds seed state ∧ ∀ entry, 0 < (state.block entry).mass → property entry.1

private lemma RunReady.ofPrefix {pre post : RuntimeCtx .quantum} {History : Type} [Fintype History]
    (env : Model.Environment) (incoming : State pre Reference (Model.HiddenState × History))
    (seed : post.register.Index) (property : Store post → Prop) (code : Circuit Model pre post)
    (ready : ReadyAfterPrefix env incoming seed property code) :
    RunReady seed property (code.execute env Reference incoming) :=
  ready

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
