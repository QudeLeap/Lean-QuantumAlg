/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.SavedBank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Readout
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Locality.Inverse

/-! # The actual retained inverse Fourier rows following one mathematical source feed -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source Query.Sparse.Sequence

noncomputable section

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low totalBits : Nat} {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (ports : Ports outer totalBits (seedActiveWidth high low))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [Fintype History]

private abbrev sparseInverseCode :=
  liftedInverse (operations := BitWord.model) (services := services)
    (allowAllocation := true) ports

private def sparseReadBank
    (returned : State outer Reference (services.HiddenState ×
      (History × (bank.commonCode services).Path))) :=
  State.associateSequenceHistory
    ((sparseInverseCode ports services).execute environment Reference returned)

private lemma sparseReadBank_reference_action
    (operator : UnitaryOperator Reference)
    (returned : State outer Reference (services.HiddenState ×
      (History × (bank.commonCode services).Path))) :
    sparseReadBank bank ports services environment Reference
        (returned.applyUnitary (fun _ => referenceAction operator)) =
      (sparseReadBank bank ports services environment Reference returned).applyUnitary
        (fun _ => referenceAction operator) := by
  have commute := window_sourceInverse_reference_unitary (operations := BitWord.model)
    (services := services) (allowAllocation := true) ports environment Reference operator returned
  unfold sparseReadBank State.associateSequenceHistory
  rw [commute, map_history_reference_action]

variable {before later : Nat}
  (scratch : CWriteRef outer (.finite 2))
  (wirePosition : ∀ bit, ports.wires bit = commonWindowWire bank bit)
  {S : Register}
  (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
  (state : State outer (S.prod Reference) (services.HiddenState × History))

private def sparseFedMeasured :=
  let reset := actualWindowResetCode ports scratch services
  let returned := sparseFedBank (S := S) bank ports scratch coordinates services environment
    Reference state
  completeWindowReadout reset (bank.commonCode services) (sparseInverseCode ports services)
    environment (S.prod Reference) returned

include wirePosition in
private lemma sparse_fed_measured_eq_saved
    (future : FutureZeroSupported (S := S) (Reference := Reference) (before := before)
      (active := seedActiveWidth high low) (later := later) coordinates state) :
    let reset := actualWindowResetCode ports scratch services
    let tail := (bank.commonCode services).seq (sparseInverseCode ports services)
    let operator := sparseSavedSourceOperator (S := S) (high := high) (low := low)
      (before := before) (later := later) coordinates Reference
    sparseFedMeasured (S := S) bank ports services environment Reference scratch coordinates state =
      ((reset.seq tail).execute environment (S.prod Reference) state).applyUnitary
        (fun _ => referenceAction operator) := by
  intro reset tail operator
  let input := sparseResetBeforeSeed (S := S) ports scratch services environment Reference state
  have bankLaw := sparse_fed_bank_eq_saved (S := S) (before := before) (later := later)
    bank ports scratch wirePosition coordinates services environment Reference state future
  let last := sparseInverseCode ports services
  let point := bank.commonCode services
  have natural : ReferenceNatural last environment :=
    window_sourceInverse_reference_unitary (allowAllocation := true) ports environment
  let finish := completeWindowReadout reset point last environment (S.prod Reference)
    (History := History)
  have transported := congrArg finish bankLaw
  have pass := complete_window_readout_reference_action reset point last environment
    (S.prod Reference) natural operator (point.execute environment (S.prod Reference) input)
  have literal := complete_window_readout_actual reset point last environment
    (S.prod Reference) state
  exact transported.trans (pass.trans (congrArg (fun returned =>
    returned.applyUnitary (fun _ => referenceAction operator)) literal))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
