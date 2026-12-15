/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Recorded.Base
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.InverseBlocks

/-! # The existing chronological retag composes the complete earlier and later outcome kernels -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

private def sequenceReturnMap {Store Hidden History First Last : Type} :
    Store × (Hidden × ((History × First) × Last)) →
      Store × (Hidden × (History × (First × Last))) :=
  Prod.map id (Prod.map id (Equiv.prodAssoc History First Last))

private lemma sequence_history_as_original_record {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {Hidden History First Last : Type}
    [Fintype Hidden] [Fintype History] [Fintype First] [Fintype Last]
    (output : State ctx Reference (Hidden × ((History × First) × Last))) :
    State.associateSequenceHistory output =
      @ExecutionState.mapClassical _ _ _ _ _ (Classical.decEq _) output sequenceReturnMap := by
  unfold State.associateSequenceHistory State.mapHistory
  exact ExecutionState.executionState_mapClassical_congr_decision output _ sequenceReturnMap
    (fun _ => rfl) _ _

variable {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {Original Hidden History First Last PointBits LastBits : Type}
    [Fintype Original] [Fintype Hidden] [Fintype History] [Fintype First] [Fintype Last]
    [Fintype PointBits] [Fintype LastBits]
    {input : ExecutionState Original (ctx.register.prod Reference)}
    {middle : State ctx Reference (Hidden × (History × First))}
    {returned : State ctx Reference (Hidden × ((History × First) × Last))}
    (first : AlignedMeasuredColumn (Outcome := PointBits) input middle)
    (last : AlignedMeasuredColumn (Outcome := LastBits) middle returned)

private def aligned_chronology_record_step :=
  let tail := change_kernel_source first.exactOutput last.kernel
  let join := sequence_history_as_original_record tail.output
  let combined := certified_bank_readout first.kernel tail join
  let saved := (change_kernel_source_output first.exactOutput last.kernel).trans last.exactOutput
  let observed := congrArg (State.associateSequenceHistory (First := First) (Second := Last)
    (Hidden := Hidden) (History := History)) saved
  certify_kernel_output combined observed

private lemma aligned_record_operator_product (entry : Original) (mask : PointBits × LastBits) :
    (aligned_chronology_record_step first last).kernel.operator entry mask =
      last.kernel.operator (first.kernel.record entry mask.1) mask.2 *
        first.kernel.operator entry mask.1 := by
  change (change_kernel_source first.exactOutput last.kernel).operator
      (first.kernel.record entry mask.1) mask.2 * first.kernel.operator entry mask.1 = _
  rw [change_kernel_source_operator]

private lemma aligned_record_actual_output (entry : Original) (mask : PointBits × LastBits) :
    (aligned_chronology_record_step first last).kernel.record entry mask =
      sequenceReturnMap (last.kernel.record (first.kernel.record entry mask.1) mask.2) := by
  change sequenceReturnMap ((change_kernel_source first.exactOutput last.kernel).record
    (first.kernel.record entry mask.1) mask.2) = _
  rw [change_kernel_source_record]

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
