/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Kernel.Projection

/-! # The certified chronological kernel has the same raw physical column and return Store -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.Modular Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def raw_fed_aligned_projections {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
    {last : Circuit (Call.Control.model services) outer outer true}
    (same : (rawFedSourceHead bank ports scratch coordinates services environment Reference).code =
      last) :=
  let raw := raw_fed_source_path_kernel bank ports scratch coordinates services environment spec
    Reference state clear
  let aligned := retype_raw_fed_aligned_kernel bank ports scratch coordinates services environment
    spec Reference state clear same
  let concrete := raw_fed_measured_window_blocks bank ports scratch coordinates services
    environment spec Reference state clear
  let column := retype_path_kernel_column same raw
  let saved := retype_path_kernel_store same raw
  fun entry mask =>
    (PLift.up (show aligned.kernel.operator entry mask = concrete.operator entry mask
      from column entry mask),
      PLift.up (show (aligned.kernel.record entry mask).1 = (concrete.record entry mask).1
        from saved entry mask))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
