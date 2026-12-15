/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Protected.Readback
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.CertProjections

/-! # Retag the same protected physical readout through the known window code equality -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] raw_fed_bank_partition_blocks raw_fed_measured_window_blocks
  retype_raw_fed_aligned_kernel

private lemma readout_trace_of_retagged_store {Value : Type} (trace : Value → Prop)
    {actual raw : Value} (equal : actual = raw) (observed : trace raw) : trace actual :=
  (congrArg trace equal).mpr observed

private def ProtectedReadoutTrace {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (prior : Store ctx) (digit : Bits active)
    (returned : Store ctx) : Prop :=
  @WindowWriteTrace Unit ctx total (fun _ => active) (fun _ => writtenReadoutCoordinate ports)
    ports.results prior returned [()] (digit, ())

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
  (free : ReadbackResultKeysFree bank ports scratch)
  {last : Circuit (Call.Control.model services) outer outer true}
  (layout : (rawFedSourceHead bank ports scratch coordinates services environment Reference).code =
    last)

private def protected_aligned_readout_trace
    (entry : Store outer × (services.HiddenState × History))
    (mask : BankReadbackMask bank services) :=
  let observed := @protected_bank_readout_trace params capacity rows high low total before later
    outer bank ports scratch S coordinates services environment spec Reference History historyFinite
    state clear free
  let project := @raw_fed_aligned_projections params capacity rows high low total before later
    outer bank ports scratch S coordinates services environment spec Reference History historyFinite
    state clear last layout
  let exactRecord := (project entry mask).2
  let trace := observed entry mask
  let law := ProtectedReadoutTrace ports entry.1 mask.2
  PLift.up (readout_trace_of_retagged_store law exactRecord.down trace.down)

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
