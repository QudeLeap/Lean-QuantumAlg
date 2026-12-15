/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Trace.Composition
import all QuantumAlg.Core.Execution.Trace.Bounds
import all QuantumAlg.Core.Execution.Trace.Boundary
import all QuantumAlg.Core.Execution.Classical.Retained.Bounds
import all QuantumAlg.Core.Execution.Measurement.Cells.Bounds
import all QuantumAlg.Core.Base.Accounting.Context

/-! # Consecutive allocations fit in the returned frame -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution

private def fitsReturnedFrame {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    (code : Circuit model pre post) : Prop :=
  ∀ path, code.peakResidentSpace path ≤ post.residentSpace ∧
    code.peakAuxiliarySpace path ≤ post.auxiliarySpace

private lemma fitsReturnedFrame.seq {model : ExecutionModel} {pre mid post : RuntimeCtx model.kind}
    {first : Circuit model pre mid} {next : Circuit model mid post}
    (start : fitsReturnedFrame first) (last : fitsReturnedFrame next) :
    fitsReturnedFrame (first.seq next) := by
  intro path
  have before := start path.1
  have after := last path.2
  rw [Circuit.peakResidentSpace_seq, Circuit.peakAuxiliarySpace_seq]
  exact ⟨SpacePool.max_le (before.1.trans ((next.input_residentSpace_le_peak path.2).trans
    after.1)) after.1,
    SpacePool.max_le (before.2.trans ((next.input_auxiliarySpace_le_peak path.2).trans
      after.2)) after.2⟩

private lemma sequence_space_after_allocations {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} {first : Circuit model pre post}
    (fit : fitsReturnedFrame first) (next : Circuit model post post)
    (path : (first.seq next).Path) :
    (first.seq next).peakResidentSpace path ≤ next.peakResidentSpace path.2 ∧
      (first.seq next).peakAuxiliarySpace path ≤ next.peakAuxiliarySpace path.2 := by
  rw [Circuit.peakResidentSpace_seq, Circuit.peakAuxiliarySpace_seq]
  exact ⟨SpacePool.max_le ((fit path.1).1.trans (next.input_residentSpace_le_peak path.2)) le_rfl,
    SpacePool.max_le ((fit path.1).2.trans (next.input_auxiliarySpace_le_peak path.2)) le_rfl⟩


end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
