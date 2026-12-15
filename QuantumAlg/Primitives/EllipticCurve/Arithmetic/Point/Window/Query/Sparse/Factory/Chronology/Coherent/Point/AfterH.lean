/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Column.Suffix.Code

/-! # Exact full-path equivalence of the literal Point and actual post-feed suffix -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

open Execution

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity high low : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
  (data : WindowProgramData params capacity high low ctx bounded)
  {services : ClassicalOracleModel}

private def grouped_point_after_h (services : ClassicalOracleModel) :
    Circuit.OperationalEquiv (data.commonGroupedPoint (services := services))
      (data.commonChainAfterHCode (services := services)) :=
  let pair := data.pointQueryPair (services := services)
  let division := (data.commonChainChildren (services := services)).divide
  let rest := (data.commonPointMultiply (services := services)).seq
    ((data.commonPointReflect (services := services)).seq (data.pointFinish (services := services)))
  Circuit.seqAssocOperationalEquiv pair division rest

private def complete_point_after_h_paths (services : ClassicalOracleModel) :=
  (data.commonPointPaths (services := services)).trans
    (data.grouped_point_after_h services).path

private def literal_point_after_h_execute
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :=
  let literal := data.completePointCode (services := services)
  let grouped := data.commonGroupedPoint (services := services)
  let afterH := data.commonChainAfterHCode (services := services)
  let paths := data.commonPointPaths (services := services)
  let join := data.grouped_point_after_h services
  let same := execute_transported_trans literal grouped afterH paths join.path environment
    Reference (data.literal_point_common_execute environment Reference)
    (join.execute environment Reference) state
  PLift.up same

private def literal_point_after_h_blocks
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :=
  let before := (data.completePointCode (services := services)).execute environment Reference state
  let after := (data.commonChainAfterHCode (services := services)).execute
    environment Reference state
  let back := historyBack (Hidden := services.HiddenState) (History := History)
    (data.complete_point_after_h_paths services)
  let same := (data.literal_point_after_h_execute environment Reference state).down
  let carry := blocks_of_history_equiv before after back same
  let literal := data.complete_point_code_blocks environment Reference state
  let Returned := Store ctx ×
    (services.HiddenState × (History × (data.commonChainAfterHCode (services := services)).Path))
  let transport := congrArg (fun matrices (result : Returned) =>
    matrices (result.1, back result.2)) literal
  PLift.up (carry.trans transport)

end

end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
