/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.QueryFloor
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Resources
import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.MeasurementCount
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.QueryShape
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.ResetMeasurementCount
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Resources

/-! # Exact measurement count and minimum query work of each paid window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit ClassicalAlgorithms.Modular
open Query.Sparse.Sequence Sampling Sampling.Recovery
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private abbrev readoutEvent (services : ClassicalOracleModel) :
    Resource.Event (StoredWordInput.model services) :=
  .measurement (2 : ℕ+)

private abbrev readoutCount {services : ClassicalOracleModel}
    {before after : RuntimeCtx .quantum} {allows : Bool}
    (code : Circuit (StoredWordInput.model services) before after allows) (path : code.Path) :
    Nat := ResourcePool.count (readoutEvent services) (code.resourcePool path)

private lemma actualWindowResetCode_readoutCount {ctx : RuntimeCtx .quantum}
    {totalBits active : Nat}
    (ports : QuantumFourierTransform.Semiclassical.Window.Ports ctx totalBits active)
    (output : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel)
    (path : (actualWindowResetCode ports output services).Path) :
    readoutCount (actualWindowResetCode ports output services) path = active := by
  let bitCode := fun bit : Fin active => resetWire (ports.wires bit) (ports.qubits bit)
    output services
  let reset := Circuit.forRange active bitCode
  have embed := Circuit.resourcePool_embed (allowAllocation := true)
    (ContextEmbedding.identity ctx) reset path
  have count := Circuit.forRange_event_count (readoutEvent services) active bitCode 1
    (fun bit selected => resetWire_measurements (ports.wires bit) (ports.qubits bit)
      output services selected) path
  exact (congrArg (ResourcePool.count (readoutEvent services)) embed).trans
    (count.trans (Nat.mul_one active))

private lemma liftedInverse_readoutCount {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : QuantumFourierTransform.Semiclassical.Window.Ports ctx totalBits active)
    (services : ClassicalOracleModel) :
    let code := QuantumFourierTransform.Semiclassical.Window.liftedInverse
      (operations := BitWord.model) (services := services) (allowAllocation := true) ports
    ∀ path : code.Path, readoutCount code path = active := by
  intro code path
  let inverse := QuantumFourierTransform.Semiclassical.Window.inverseCode
    (operations := BitWord.model) (services := services) ports
  have embed := Circuit.resourcePool_embed (allowAllocation := true)
    (ContextEmbedding.identity ctx) inverse path
  exact (congrArg (ResourcePool.count (readoutEvent services)) embed).trans
    (QuantumFourierTransform.Semiclassical.Window.inverseCode_measurement_count ports path)

private def ScopedCutCharge {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (w high low : Nat) (code : Circuit (StoredWordInput.model services) ctx ctx) : Prop :=
  (∀ path : code.Path, readoutCount code path = 8 * w + 2 * (high + low + 1)) ∧
    ∀ path : code.Path, BankScopeProgramData.bankFloor w high low ≤
      ResourcePool.weightedCount Resource.Event.classicalOperationWeight (code.resourcePool path)

private lemma cut_count (a b : Nat) : a + (b + a) = b + 2 * a := by omega

private lemma counted_sequence {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (event : Resource.Event model) (reset bank inverse : Circuit model ctx ctx)
    (active amount : Nat)
    (first : ∀ path, ResourcePool.count event (reset.resourcePool path) = active)
    (second : ∀ path, ResourcePool.count event (bank.resourcePool path) = amount)
    (last : ∀ path, ResourcePool.count event (inverse.resourcePool path) = active) :
    let code := reset.seq (bank.seq inverse)
    ∀ path, ResourcePool.count event (code.resourcePool path) = amount + 2 * active := by
  intro code path
  have one := Circuit.resourcePool_count_seq reset (bank.seq inverse) event path
  have two := Circuit.resourcePool_count_seq bank inverse event path.2
  have suffix := two.trans (congrArg₂ (· + ·) (second path.2.1) (last path.2.2))
  exact (one.trans (congrArg₂ (· + ·) (first path.1) suffix)).trans (cut_count active amount)

private abbrev paidWork {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (code : Circuit (StoredWordInput.model services) ctx ctx) (path : code.Path) :=
  ResourcePool.weightedCount Resource.Event.classicalOperationWeight (code.resourcePool path)

private lemma paid_sequence {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (reset bank inverse : Circuit (StoredWordInput.model services) ctx ctx)
    {minimum : Nat} (paid : ∀ path, minimum ≤ paidWork bank path) :
    ∀ path, minimum ≤ paidWork (reset.seq (bank.seq inverse)) path := by
  intro path
  have middle := (paid path.2.1).trans (Nat.le_add_right _ (paidWork inverse path.2.2))
  have suffix := middle.trans_eq (StoredWordInput.classicalWeight_seq bank inverse path.2).symm
  exact (suffix.trans (Nat.le_add_left _ _)).trans_eq
    (StoredWordInput.classicalWeight_seq reset (bank.seq inverse) path).symm

private lemma charged_cut {ctx : RuntimeCtx .quantum} {total w rows high low : Nat}
    {p : Arithmetic.Sparse.Parameters} (data : BankScopeProgramData p w rows high low ctx)
    (services : ClassicalOracleModel) (reflection : WindowReflection w) (spec : ModulusSpec w)
    (ports : Ports ctx total (high + low + 1)) (output : CWriteRef ctx (.finite 2)) :
    let bank := data.bankWithScopedQueries services reflection
    ScopedCutCharge w high low ((actualWindowResetCode ports output services).seq (bank.seq
      (liftedInverse (operations := BitWord.model) (services := services)
        (allowAllocation := true) ports))) := by
  intro bank
  let reset := actualWindowResetCode ports output services
  let inverse := liftedInverse (operations := BitWord.model) (services := services)
    (allowAllocation := true) ports
  exact ⟨counted_sequence (readoutEvent services) reset bank inverse (high + low + 1) (8 * w)
      (actualWindowResetCode_readoutCount ports output services)
      (data.bankWithScopedQueries_measurement_count services reflection spec)
      (liftedInverse_readoutCount ports services),
    paid_sequence reset bank inverse (data.bankWithScopedQueries_floor services reflection)⟩

private lemma retained_cut_charge {ctx : RuntimeCtx .quantum} {w rows high low : Nat}
    {p : Arithmetic.Sparse.Parameters} (data : BankScopeProgramData p w rows high low ctx)
    (services : ClassicalOracleModel) (reflection : WindowReflection w) (spec : ModulusSpec w)
    (n start : Nat) (fits : start + (high + low + 1) ≤ n) :
    let reset := retainedWindowReset data n start fits services
    let bank := (retainWindowBankData data n).bankWithScopedQueries services reflection
    let inverse := liftedInverse (operations := BitWord.model) (services := services)
      (allowAllocation := true) (retainedWindowPorts data n start fits)
    ScopedCutCharge w high low (reset.seq (bank.seq inverse)) :=
  charged_cut (retainWindowBankData data n) services reflection spec
    (retainedWindowPorts data n start fits) (MeasurementCells.reference ctx 2 (2 * n + 1) 0)

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ w)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (reflection : WindowReflection w) (spec : ModulusSpec w)

include spec in
private lemma first_cut_charge (index : WindowIndex (s + 4)) :
    ScopedCutCharge w (index.queryHighRemaining w) (index.queryLowWidth w)
      (scopedFirstStep base w s empty params within odd nontrivial services reflection index) :=
  retained_cut_charge
    (chronologicalBankProgramData base w s empty params within odd nontrivial index)
    services reflection spec (s + 4) index.start (chronological_window_within index w)

include spec in
private lemma later_cut_charge (index : WindowIndex (s + 4)) :
    ScopedCutCharge w (index.queryHighRemaining w) (index.queryLowWidth w)
      (scopedPaidStep base w s empty params within odd nontrivial services reflection index) :=
  charged_cut (retryWindowData base w s empty params within odd nontrivial index)
    services reflection spec (retryWindowPorts base w s empty params within odd nontrivial index)
    (retryResetResult base w s empty)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
