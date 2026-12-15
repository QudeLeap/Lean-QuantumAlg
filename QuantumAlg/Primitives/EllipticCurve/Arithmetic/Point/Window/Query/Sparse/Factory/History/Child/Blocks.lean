module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.History.Child
import all QuantumAlg.Core.Execution.State.Coordinates
import all QuantumAlg.Core.Algorithm.ExecutionState.Map.Blocks

/-! # Complete child density blocks under the actual history association -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Source.SeedHExecutionSource

lemma withSuffix_block {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {Reference : Register}
    {History : Type} [historyFinite : Fintype History]
    (source : SeedHExecutionSource params capacity ctx services Reference History)
    (suffix : Circuit (Call.Control.model services) ctx ctx false)
    (record : Store ctx × (services.HiddenState × (History × (Unit × (Unit × suffix.Path))))) :
    ((source.withSuffix suffix).execute source.environment Reference source.state).block record =
      (suffix.execute source.environment Reference source.actualState).block
        ((Sequence.seedHDivisionRecordEquiv ctx services History suffix.Path).symm record) := by
  classical
  rw [withSuffix_execute]
  unfold State.mapHistory
  let outputState := suffix.execute source.environment Reference source.actualState
  let labels := Sequence.seedHDivisionRecordEquiv ctx services History suffix.Path
  have coordinate := ExecutionState.coordinate_mapClassical_block outputState labels record
  exact (ExecutionState.mapClassical_block_congr_decision outputState
    (fun entry => (entry.1,
      (Sequence.seedHDivisionHistoryEquiv services History suffix.Path) entry.2))
    labels (fun entry => rfl) record _ _).trans coordinate

end Query.Sparse.Source.SeedHExecutionSource
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
