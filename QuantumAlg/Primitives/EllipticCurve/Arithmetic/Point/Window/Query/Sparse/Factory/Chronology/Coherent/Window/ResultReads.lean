/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RecordKeys
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Common.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule

/-! # Every original result cell is protected from reset, table work, and point feedback writes -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma retained_reset_scratch_avoids_result {ctx : RuntimeCtx .quantum}
    (totalBits : Nat) (position : BitPosition totalBits) :
    (MeasurementCells.reference ctx 2 (2 * totalBits + 1) 0).key ∉
      (CInputRef.storage
        (retainedWindowResults ctx totalBits position).toCStorageRef).storageKeys :=
  fun named => retainedWindowReset_separate ctx totalBits position
    (List.mem_singleton.mp named)

private def retained_feedback_result_read_free {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (totalBits : Nat) (position : BitPosition totalBits) :=
  let retained := retainWindowBankData bank totalBits
  let table := terminalTableFrame (MeasurementCells.context ctx 2 (2 * totalBits + 1))
    capacity high low
  let observed := CInputRef.storage (retainedWindowResults ctx totalBits position).toCStorageRef
  PLift.up (feedback_scope_ports_free retained (table.2.transport.liftInput observed))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
