/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.Allocation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.BankTable
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.Actual.Chain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Common

/-! # Reference naturality of the actual paid two-allocation sparse bank

Both original lexical allocators supply their actual cells, transports and
frames internally. The same paid table runs before the same feedback allocation
and original six-query common Chain. All old Store fibers, persistent service
state, overwritten cells and actual allocation/measurement paths remain present
[dW19, qcnotes.tex:5381,5405,5409,5420].
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables

namespace Query.Sparse.Sequence.BankScopeProgramData

/-- The actual allocators and bank data supply every paid-table and child law internally. -/
private lemma commonCode_reference_natural {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {outer : RuntimeCtx .quantum}
    (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment) :
    ReferenceNatural (data.commonCode services) environment := by
  unfold commonCode
  apply withCellsWithQuantumWires_reference_natural
  intro tableCtx tableCells tableDistinct tableLift tableSeparated tableSame tableExtension
  change ReferenceNatural
    (data.commonTableCode services
      ⟨tableCells, tableDistinct, tableLift, tableSeparated, tableSame, tableExtension⟩)
    environment
  unfold commonTableCode
  refine (data.actual_table_reference_natural
    ⟨tableCells, tableDistinct, tableLift, tableSeparated, tableSame, tableExtension⟩
    services environment).seq ?_
  apply withCellsWithQuantumWires_reference_natural
  intro feedbackCtx cells distinct lift separated same extension
  exact ReferenceNatural.embed_identity
    ((bankColumnData data
      ⟨tableCells, tableDistinct, tableLift, tableSeparated, tableSame, tableExtension⟩
      ⟨cells, distinct, lift, separated, same, extension⟩).commonChainCode_reference_natural
        environment)

end Query.Sparse.Sequence.BankScopeProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
