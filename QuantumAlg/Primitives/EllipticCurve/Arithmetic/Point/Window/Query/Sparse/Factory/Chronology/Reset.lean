/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.ResetRead

/-! # The actual sparse reset preserves the original paid input reads -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

variable {ctx : RuntimeCtx .quantum} {Reference : Register} {shape : CShape}
  (read : CInputRef ctx shape) (valid : shape.Value → Prop)

variable (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)

private lemma actual_window_reset_preserves_reads {totalBits active : Nat}
    (ports : Ports ctx totalBits active) (scratch : CWriteRef ctx (.finite 2))
    (separate : scratch.key ∉ read.storageKeys)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (supported : ReadSupport state read valid) :
    ReadSupport ((actualWindowResetCode ports scratch services).execute environment Reference state)
      read valid := by
  simp only [actualWindowResetCode, Circuit.execute_identity_embed]
  exact reset_range_preserves_reads read valid services environment active ports.wires
    (fun bit => QubitReadouts.outputAt _ (ports.qubits bit) scratch)
    (fun bit => QuditShift.qubitRealizations _ _ (ports.qubits bit) .empty)
    (fun bit => by rw [QubitReadouts.outputAt_key]; exact separate) state supported

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
