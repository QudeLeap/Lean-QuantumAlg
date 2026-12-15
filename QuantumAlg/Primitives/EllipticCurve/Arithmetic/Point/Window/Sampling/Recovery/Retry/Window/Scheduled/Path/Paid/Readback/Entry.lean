/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Paid.Readback.ScalarReads

/-! # Protected scheduled reads on a fixed paid entry for every measured mask -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Sampling.Recovery Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

variable {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type}
    [historyFinite : Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
    {last : Circuit (Call.Control.model services) outer outer true}
    (same : (rawFedSourceHead bank ports scratch coordinates services environment Reference).code =
      last)
    (entry : ScheduledPathPaidReadEntry outer services History)

private lemma raw_fed_path_paid_reads_for_entry
    (keys : ScheduledPathResultReadKeys bank ports scratch) :
    ∀ mask : ScheduledPathPaidReadMask bank services,
      let readback := @raw_fed_path_paid_store_readback params capacity rows high low total
        before later outer bank ports scratch S coordinates services environment spec Reference
        History historyFinite state clear last same
      ScheduledPathProtectedReads ports entry.1 (readback.paid entry mask) :=
  fun mask =>
    @raw_fed_path_paid_point_protected_reads params capacity rows high low total before later
      outer bank ports scratch S coordinates services environment spec Reference History
      historyFinite state clear last same entry mask keys

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
