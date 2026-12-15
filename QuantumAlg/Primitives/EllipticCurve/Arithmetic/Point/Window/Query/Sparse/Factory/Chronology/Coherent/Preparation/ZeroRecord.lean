/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reset
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Preparation.Reset
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Reset.Range

/-! # The paid reset retains its real zero record on the already clear active bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical.Window

noncomputable section

attribute [local instance] Classical.decEq

private instance sparseResetDimensionNeZero (dimension : ℕ+) : NeZero (dimension : Nat) :=
  ⟨Nat.ne_of_gt dimension.property⟩

variable {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
  (ports : Ports ctx totalBits active)
  (scratch : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel)

private abbrev zeroResetChild (index : Fin active) :=
  QuditShift.resetCircuit (ports.wires index)
    (QubitReadouts.outputAt _ (ports.qubits index) scratch)
    (QuditShift.qubitRealizations _ _ (ports.qubits index) .empty)
    BitWord.model services false

private def zeroResetChildRecord (index : Fin active) (store : Store ctx) :
    Store ctx × (zeroResetChild ports scratch services index).Path :=
  let output := QubitReadouts.outputAt _ (ports.qubits index) scratch
  let shifts := QuditShift.qubitRealizations _ _ (ports.qubits index) .empty
  (store.write output (.finite 0),
    QuditShift.resetCircuitPath (allowAllocation := false) (ports.wires index)
      output shifts 0 BitWord.model services)

private def chronologicalZeroResetRecord :
    Store ctx → Store ctx × (actualWindowResetCode ports scratch services).Path :=
  Circuit.forRangeStoreRecord active (zeroResetChild ports scratch services)
    (zeroResetChildRecord ports scratch services)

private lemma chronological_zero_reset_execute
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (supported : ∀ index, QuditShift.WireSupported (ports.wires index) 0 state) :
    (actualWindowResetCode ports scratch services).execute environment Reference state =
      state.mapClassical (fun entry =>
        let returned := chronologicalZeroResetRecord ports scratch services entry.1
        (returned.1, (entry.2.1, (entry.2.2, returned.2)))) := by
  let body := zeroResetChild ports scratch services
  let record := zeroResetChildRecord ports scratch services
  let good : {Earlier : Type} → [Fintype Earlier] →
      State ctx Reference (services.HiddenState × Earlier) → Prop :=
    fun {_} _ input => ∀ index, QuditShift.WireSupported (ports.wires index) 0 input
  have embeds := Circuit.execute_identity_embed (model := Call.Control.model services)
    (allowAllocation := true) (Circuit.forRange active body) environment Reference state
  refine embeds.trans (window_reset_range_records_on_invariant active body environment
    Reference record good ?_ ?_ state supported)
  · intro index earlier _ input clear
    exact window_preparation_reset_zero_record (ports.wires index)
      (QubitReadouts.outputAt _ (ports.qubits index) scratch)
      (QuditShift.qubitRealizations _ _ (ports.qubits index) .empty)
      environment input (clear index)
  · intro index earlier _ input clear focus
    exact actual_window_reset_one_preserves ports scratch index services environment Reference
      input (ports.wires focus) (clear focus)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
