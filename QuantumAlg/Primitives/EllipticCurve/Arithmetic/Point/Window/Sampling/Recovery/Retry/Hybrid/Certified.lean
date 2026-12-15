/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Scan
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Flag
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Selection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Verifier
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Distribution
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Operands
import all QuantumAlg.Core.Execution.Circuit.Support.Sequence

/-! # Small-order certification through an arbitrary measured branch -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve PreparedReset
open Sampling Sampling.Recovery

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private lemma certified_selected_support {services : ClassicalOracleModel}
    {base mid post : RuntimeCtx .quantum} {shape : CShape} {R : Register}
    (environment : (StoredWordInput.model services).Environment)
    (first : Circuit (StoredWordInput.model services) base mid)
    (scanned measured : Circuit (StoredWordInput.model services) mid post)
    (flag : CInputRef mid .bit) (saved : CInputRef mid shape) (output : CInputRef post shape)
    (input : OracleInput services base R)
    (claim : shape.Value → Prop)
    (decision : ∀ entry,
      0 < ((first.execute environment R (State.skip input.state)).block entry).mass →
        (entry.1.read flag).toBool = true ∧ claim (entry.1.read saved))
    (preserved : carriesRead environment scanned saved output) :
    let run := storedOutputRun (first.seq (.ifBit flag scanned measured)) output
    ∀ value ∈ (run.outputDistribution environment input).support, claim value := by
  intro run
  let state := State.skip input.state
  have selected : run.outputDistribution environment input =
      (storedOutputRun (first.seq scanned) output).outputDistribution environment input :=
    supported_branch_output first flag scanned measured output environment input true
      (fun entry live => (decision entry live).1)
  rw [selected]
  refine stored_output_supported_of_records (first.seq scanned) output claim
    environment input ?_
  exact Circuit.supported_store_seq environment first scanned R state
    (fun store => claim (store.read output))
    (preserved _ claim (fun entry live => (decision entry live).2))

private lemma claim_of_certified_word {w s : Nat} {data : Input.Witness w s}
    {value : (retryOutputShape s).Value} {claim : (retryOutputShape s).Value → Prop}
    (solves : ∀ word : CShape.Value (.unsignedWord (s + 4)),
      CertifiedScalar data word.toNat → claim (.optionSome word))
    (found : ∃ word, value = .optionSome word ∧ CertifiedScalar data word.toNat) :
    claim value := by
  obtain ⟨word, rfl, verified⟩ := found
  exact solves word verified

private lemma certified_scan_support {services : ClassicalOracleModel}
    {base post : RuntimeCtx .quantum} {w scalarWidth : Nat} {R : Register}
    (environment : (StoredWordInput.model services).Environment)
    (source : CInputRef base (Input.shape w scalarWidth))
    (witness : Input.Witness w scalarWidth) (input : OracleInput services base R)
    (legal : PositiveReadDomain (State.skip input.state) source (Input.valid witness))
    (small : witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (scanned measured :
      Circuit (StoredWordInput.model services) (scanContext base w scalarWidth) post)
    (output : CInputRef post (retryOutputShape scalarWidth))
    (preserved : carriesRead environment scanned (scanOutput base w scalarWidth) output)
    (claim : (retryOutputShape scalarWidth).Value → Prop)
    (solves : ∀ word : CShape.Value (.unsignedWord (scalarWidth + 4)),
      CertifiedScalar witness word.toNat → claim (.optionSome word)) :
    let first := testedOrder base w scalarWidth services source
    let flag := scanFlag base w scalarWidth
    let run := storedOutputRun (first.seq (.ifBit flag scanned measured)) output
    ∀ value ∈ (run.outputDistribution environment input).support, claim value := by
  intro first flag run
  refine certified_selected_support environment first scanned measured flag
    (scanOutput base w scalarWidth) output input claim ?_ preserved
  intro entry live
  have choice := small_order_records base w scalarWidth environment source witness
    (State.skip input.state) legal small entry live
  exact ⟨choice.1, claim_of_certified_word solves choice.2⟩

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
