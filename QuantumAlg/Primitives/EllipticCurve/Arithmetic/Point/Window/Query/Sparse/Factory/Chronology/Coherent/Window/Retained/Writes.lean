/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Bank.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.ResultReads

/-! # All prior physical result cells survive the actual scoped bank before this window writes -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def retained_readout_scratch (ctx : RuntimeCtx .quantum) (total : Nat) :=
  MeasurementCells.reference ctx 2 (Nat.add (Nat.mul 2 total) 1) 0

private abbrev RetainedReadoutCtx (ctx : RuntimeCtx .quantum) (total : Nat) :=
  MeasurementCells.context ctx 2 (Nat.add (Nat.mul 2 total) 1)

private abbrev RetainedReadoutEntry (ctx : RuntimeCtx .quantum) (total : Nat)
    (services : ClassicalOracleModel) (History : Type) :=
  Store (RetainedReadoutCtx ctx total) × (services.HiddenState × History)

private abbrev RetainedReadoutClear
    {ctx : RuntimeCtx .quantum} {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total start : Nat}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (within : start + seedActiveWidth high low ≤ total)
    {R : Register} {H : Type} [Fintype H]
    (state : State (RetainedReadoutCtx ctx total) R H) :=
  ∀ bit, QuditShift.WireSupported ((retainedWindowPorts bank total start within).wires bit) 0 state

private lemma separated_record_reads
    {Entry Outcome Value : Type} (old : Entry → Value) (new : Entry → Outcome → Value)
    {Scratch Work Column : Prop}
    (preserved : Scratch → Work → Column →
      ∀ entry outcome, PLift (new entry outcome = old entry))
    (scratch : Scratch) (working : Work) (columns : Column) :
    ∀ entry outcome, new entry outcome = old entry :=
  fun entry outcome => (preserved scratch working columns entry outcome).down

private def RetainedBankReadLaw {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (start : Nat) (within : start + seedActiveWidth high low ≤ total) {S Rest : Register}
    (partition : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
      (services.HiddenState × History))
    (clear : RetainedReadoutClear bank within state)
    (position : BitPosition total) : Prop :=
  let retained := retainWindowBankData bank total
  let ports := retainedWindowPorts bank total start within
  let scratch := retained_readout_scratch ctx total
  let recorded := raw_fed_bank_partition_blocks retained ports scratch partition services
    environment spec Reference state clear
  let read : CInputRef (RetainedReadoutCtx ctx total) (.finite 2) :=
    .storage (retainedWindowResults ctx total position).toCStorageRef
  ∀ entry outcome, (recorded.record entry outcome).1.read read = entry.1.read read

private lemma retained_bank_preserves_result {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total start : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (within : start + seedActiveWidth high low ≤ total) {S Rest : Register}
    (partition : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
      (services.HiddenState × History))
    (clear : RetainedReadoutClear bank within state)
    (position : BitPosition total) :
    RetainedBankReadLaw bank start within partition services environment spec Reference
      state clear position := by
  let retained := retainWindowBankData bank total
  let ports := retainedWindowPorts bank total start within
  let scratch := retained_readout_scratch ctx total
  let read : CInputRef (RetainedReadoutCtx ctx total) (.finite 2) :=
    .storage (retainedWindowResults ctx total position).toCStorageRef
  let final := terminalTableFrame (RetainedReadoutCtx ctx total) capacity high low
  let feedback := terminalFeedbackFrame final.1 capacity low
  let scopedRead := feedback.2.transport.liftInput (final.2.transport.liftInput read)
  let scratchFree := retained_reset_scratch_avoids_result (ctx := ctx) total position
  let workFree := retained_point_work_avoids_result bank total position
  let placedFree : CommonChainReadFree (bankTerminalColumnData retained) scopedRead :=
    (retained_feedback_result_read_free bank total position).down
  let preserve := original_bank_keeps_read retained ports scratch partition services environment
    spec Reference state clear (shape := .finite 2) read
  let recorded := raw_fed_bank_partition_blocks retained ports scratch partition services
    environment spec Reference state clear
  let old (entry : RetainedReadoutEntry ctx total services History) := entry.1.read read
  let observed (entry : RetainedReadoutEntry ctx total services History) outcome :=
    (recorded.record entry outcome).1.read read
  exact separated_record_reads old observed preserve scratchFree workFree placedFree

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
