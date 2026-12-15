/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Write.Trace

/-! # Relabel a single result trace at the matching schedule entry -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma trace_of_scheduled_readout {Index : Type} {ctx : RuntimeCtx .quantum}
    {total : Nat} {width : Index → Nat}
    (position : ∀ index, Fin (width index) → BitPosition total) (index : Index)
    (refs : BitPosition total → CWriteRef ctx (.finite 2))
    (before after : Store ctx) (measured : Bits (width index))
    (recorded : WindowWriteTrace (Index := Unit) (width := fun _ => width index)
      (fun _ => position index) refs before after [()] (measured, ())) :
    WindowWriteTrace position refs before after [index] (measured, ()) := by
  refine ⟨recorded.1, ?_⟩
  intro cell outside
  apply recorded.2 cell
  intro ignored member bit
  exact outside index (List.mem_singleton_self index) bit

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
