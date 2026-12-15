/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.ActualBankBlocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Bank.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Paid.ResultRead
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Raw.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Retry.Protected.ReadFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Source.Advance
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Partition

/-! # The protected paid reads of the original point record before Fourier readout -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource Sampling Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve.WindowTables ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def retry_protected_point_partition (capacity scalarWidth : Nat)
    (position : ChronologicalPosition scalarWidth) :=
  let total := Nat.add scalarWidth 4
  let start := retry_protected_read_before scalarWidth position
  let later := retry_protected_read_after scalarWidth position
  let active := @Sampling.windowSourceWidth total capacity position
  let cut := retry_protected_read_coordinates capacity scalarWidth position
  sourceSegmentPartition (S := PairedWindowSource total) (before := start)
    (active := active) (later := later) cut

variable {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S Rest : Register}
    (digits : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register)
    {History : Type} [historyFinite : Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
    (entry : ScheduledPathPaidReadEntry outer services History)
    (point : AffinePointNativeOutcome bank services)

private def scheduled_path_point_paid_store : Store outer :=
  let measured := @raw_fed_bank_partition_blocks params capacity rows high low total outer
    bank ports scratch S Rest digits services environment spec Reference History historyFinite
    state clear
  (measured.record entry point).1

private lemma scheduled_path_paid_point_protected_reads
    (keys : ScheduledPathResultReadKeys bank ports scratch) :
    ScheduledPathProtectedReads ports entry.1
      (@scheduled_path_point_paid_store params capacity rows high low total outer bank ports
        scratch S Rest digits services environment spec Reference History historyFinite
        state clear entry point) := by
  intro cell _
  let stable := @original_bank_keeps_read params capacity rows high low total outer bank ports
    scratch S Rest digits services environment spec Reference History historyFinite state clear
  let read := CInputRef.storage (ports.results cell).toCStorageRef
  let free := keys cell
  exact (stable read free.1 free.2.1 free.2.2 entry point).down

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
