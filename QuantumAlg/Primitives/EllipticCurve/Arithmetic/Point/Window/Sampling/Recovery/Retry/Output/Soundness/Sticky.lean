/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.StoreLoop
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.Later
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.Branch
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.Verify
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built
import all QuantumAlg.Core.Execution.Circuit.Support.Sequence

/-! # Retain the borrowed input and the last checked candidate on every live retry record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit PreparedReset Sampling.Recovery
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private lemma paired_read_support_iff {ctx : RuntimeCtx .quantum} {R : Register}
    {H : Type} [Fintype H] {left right : CShape} (state : State ctx R H)
    (input : CInputRef ctx left) (result : CInputRef ctx right)
    (legal : left.Value → Prop) (certified : right.Value → Prop) :
    ReadSupport state (.product input result)
      (fun pair => legal pair.first ∧ certified pair.second) ↔
    ReadSupport state input legal ∧ ReadSupport state result certified := by
  constructor
  · intro together
    exact ⟨fun entry live => (together entry live).1, fun entry live => (together entry live).2⟩
  · intro both entry live
    exact ⟨both.1 entry live, both.2 entry live⟩

private lemma checked_retry_loop_support {services : ClassicalOracleModel}
    {pre ctx : RuntimeCtx .quantum} {left right : CShape}
    (environment : (StoredWordInput.model services).Environment)
    (first : Circuit (StoredWordInput.model services) pre ctx)
    (pending : Circuit (StoredWordInput.model services) ctx ctx) (flag : CInputRef ctx .bit)
    (input : CInputRef ctx left) (result : CInputRef ctx right)
    (legal : left.Value → Prop) (certified : right.Value → Prop)
    (count : Nat) {R : Register} {H : Type} [Fintype H]
    (state : State pre R (services.HiddenState × H))
    (opening :
      let initial := first.execute environment R state
      ReadSupport initial input legal ∧ ReadSupport initial result certified)
    (advance : ∀ (reference : Register) (history : Type) [Fintype history]
      (before : State ctx reference (services.HiddenState × history)),
      ReadSupport before input legal →
      let after := pending.execute environment reference before
      ReadSupport after input legal ∧ ReadSupport after result certified) :
    let keep := Circuit.id (model := StoredWordInput.model services) (allowAllocation := true) ctx
    let retry := Circuit.ifBit flag keep pending
    let attempts := first.seq (Circuit.forRange count (fun _ => retry))
    ReadSupport (attempts.execute environment R state) result certified := by
  let keep := Circuit.id (model := StoredWordInput.model services) (allowAllocation := true) ctx
  let retry := Circuit.ifBit flag keep pending
  let read := CInputRef.product input result
  let valid := fun pair : (CShape.product left right).Value =>
    legal pair.first ∧ certified pair.second
  have carry : Nearest.KeepsLegalInput pending environment read valid := by
    intro reference history _ before supported
    have admitted := ((paired_read_support_iff before input result legal certified).mp supported).1
    exact (paired_read_support_iff _ input result legal certified).mpr
      (advance reference history before admitted)
  have stable := ifBit_keeps_legal environment flag read valid keep pending
    (id_keeps_legal environment read valid) carry
  let initial := first.execute environment R state
  have ready := (paired_read_support_iff initial input result legal certified).mpr opening
  let combined := fun store : Store ctx => valid (store.read read)
  have repeated := supported_stores_repeat environment retry combined
    (fun _ _ before admitted => stable R before admitted) count initial ready
  let returned := (Circuit.forRange count fun _ => retry).execute environment R initial
  have both := (paired_read_support_iff returned input result legal certified).mp repeated
  exact Circuit.supported_store_seq environment first (Circuit.forRange count fun _ => retry)
    R state (fun store => certified (store.read result)) both.2

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
