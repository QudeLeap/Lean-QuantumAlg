/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Prefix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.SourceInput

/-! # One effective observation of the full mathematical feed and true measured suffix -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source Query.Sparse.Sequence

noncomputable section

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low totalBits before later : Nat} {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (ports : Ports outer totalBits (seedActiveWidth high low))
  (scratch : CWriteRef outer (.finite 2))
  {S : Register}
  (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [Fintype History]

private lemma reset_seed_pullback :
    PullsBack (resetSeedAt (S := S) bank ports scratch services environment Reference
      (History := History)) := by
  let reset := actualWindowResetCode ports scratch services
  let Ref := S.prod Reference
  have first := pullsBack_circuit reset environment Ref (History := History)
  have last := seeded_bank_output_pullback bank services environment Ref
    (History := History × reset.Path)
  intro effects
  obtain ⟨inner, later⟩ := last effects
  obtain ⟨pulled, earlier⟩ := first inner
  exact ⟨pulled, fun input =>
    (later (reset.execute environment Ref input)).trans (earlier input)⟩

private lemma feed_prepared_seed_pullback :
    PullsBack (feedPreparedSeed (S := S) bank ports scratch coordinates services environment
      Reference (History := History)) := by
  let reset := actualWindowResetCode ports scratch services
  let point := bank.commonCode services
  let inverse := sparseInverseCode ports services
  let Ref := S.prod Reference
  let lifted := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let partition := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let operator := selectedFeedOperator lifted partition Reference
  have readout := complete_window_readout_pullback reset point inverse environment Ref
    (History := History)
  have pointBack := finish_bank_pullback bank services Ref environment
    (History := History × reset.Path)
  intro effects
  obtain ⟨afterPoint, observation⟩ := readout effects
  obtain ⟨afterFeed, action⟩ := pointBack afterPoint
  refine ⟨fun record => Effect.pullbackUnitary operator (afterFeed record), fun input => ?_⟩
  let fed := input.applyUnitary (fun _ => operator)
  let returned := finishCommonBank bank services environment Ref fed
  exact (observation returned).trans ((action fed).trans
    (ExecutionState.effectWeight_applyUnitary input (fun _ => operator) afterFeed))

private lemma raw_fed_window_pullback :
    PullsBack (sparseRawFedMeasured (S := S) bank ports scratch coordinates services environment
      Reference (History := History)) := by
  have first := reset_seed_pullback (S := S) bank ports scratch services environment Reference
    (History := History)
  have last := feed_prepared_seed_pullback (S := S) bank ports scratch coordinates services
    environment Reference (History := History)
  intro effects
  obtain ⟨inner, later⟩ := last effects
  obtain ⟨pulled, earlier⟩ := first inner
  exact ⟨pulled, fun state => (later
    (resetSeedAt (S := S) bank ports scratch services environment Reference state)).trans
      (earlier state)⟩

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
