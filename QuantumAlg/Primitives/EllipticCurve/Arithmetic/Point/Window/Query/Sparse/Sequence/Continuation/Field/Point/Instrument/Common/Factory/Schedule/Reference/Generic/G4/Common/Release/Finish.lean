/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Common
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Terminal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Table
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Feedback
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Release
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Release.Path
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.History.Associativity

/-! # Release the original table after the whole actual feedback history -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution

noncomputable section

namespace Query.Sparse.Sequence.BankScopeProgramData

/-- Reassociate both complete child paths and release the original paid table. -/
private def commonTableFinishFromFeedback
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {outer : RuntimeCtx .quantum}
    (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (services : ClassicalOracleModel) (Reference : Register)
    {History : Type} [Fintype History]
    (returned :
      let table := terminalTableFrame outer capacity highRemaining lowWidth
      State table.1 Reference (services.HiddenState ×
        ((History × (data.commonPaidTableCode services table.2).Path) ×
          (data.commonFeedbackScopeCode services table.2).Path))) :
    State outer Reference (services.HiddenState × (History × (data.commonCode services).Path)) :=
  let grouped := State.associateSequenceHistory
    (Hidden := services.HiddenState) (History := History) returned
  let path := data.common_table_terminal_path services
  let terminal := State.mapHistory grouped
    (fun record => (record.1, (record.2.1, cast path.symm record.2.2)))
  data.commonTableRelease services Reference terminal

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
