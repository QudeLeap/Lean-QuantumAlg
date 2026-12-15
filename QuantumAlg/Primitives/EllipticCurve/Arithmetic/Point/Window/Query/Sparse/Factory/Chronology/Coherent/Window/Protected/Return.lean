/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Bank.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.End.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.StableInput

/-! # The recorded window retains the original protected tuple through its native readout -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma window_unchanged_through_measurement
    {ctx : RuntimeCtx .quantum} {total active : Nat} (ports : Ports ctx total active)
    (original paid returned : Store ctx) (outcome : Bits active)
    (actual : returned = outcomeStore active ports paid outcome)
    {shape : CShape} (read : CInputRef ctx shape)
    (separate : ∀ bit, (ports.output bit).key ∉ read.storageKeys)
    (earlier : paid.read read = original.read read) : returned.read read = original.read read :=
  (congrArg (fun store => store.read read) actual).trans
    ((measured_window_keeps_input active ports paid outcome read separate).trans earlier)

private def original_window_keeps_read
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state) :=
  let digits := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let measured := actual_paid_window_store bank ports scratch coordinates services environment
    spec Reference state clear
  fun {shape : CShape} (read : CInputRef outer shape)
      scratchFree workFree columnFree separated entry outcome readout =>
    let written := (measured entry outcome readout).down
    let preserved := (original_bank_keeps_read bank ports scratch digits services environment
      spec Reference state clear (shape := shape) read scratchFree workFree columnFree entry
      outcome).down
    PLift.up (window_unchanged_through_measurement ports entry.1 _ _ readout written
      (shape := shape) read separated preserved)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
