/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Saved.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.History

/-! # Retained records for the same reset, bank and inverse readout chronology -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def threeStepRecordEquiv {Store Hidden History First Second Third : Type} :
    Store × (Hidden × (((History × First) × Second) × Third)) ≃
      Store × (Hidden × (History × (First × (Second × Third)))) :=
  Equiv.prodCongr (Equiv.refl Store) (Equiv.prodCongr (Equiv.refl Hidden)
    ((Equiv.prodAssoc (History × First) Second Third).trans
      (Equiv.prodAssoc History First (Second × Third))))

private lemma three_step_block
    {model : ExecutionModel} {initial prepared retained output : RuntimeCtx model.kind}
    {Reference : Register} (prepare : Circuit model initial prepared)
    (allocate : Circuit model prepared retained) (body : Circuit model retained output)
    (environment : model.Environment) {History : Type} [Fintype History]
    (state : State initial Reference (model.HiddenState × History))
    (record : Store output × (model.HiddenState ×
      (((History × prepare.Path) × allocate.Path) × body.Path))) :
    (((prepare.seq (allocate.seq body)).execute environment Reference state).block
      (threeStepRecordEquiv record)).matrix =
      ((body.execute environment Reference
        (allocate.execute environment Reference
          (prepare.execute environment Reference state))).block record).matrix := by
  classical
  simp only [Circuit.execute_seq, State.mapHistory_comp]
  exact congrArg DensityOperator.matrix
    (Query.Sparse.Sequence.equiv_mapped_block _ threeStepRecordEquiv record)

section RetainedWindow

open Query.Sparse.Sequence.BankScopeProgramData

variable {ctx : RuntimeCtx .quantum} {total active : Nat}
  {services : ClassicalOracleModel} (ports : Ports ctx total active)
  (reset bank : Circuit (Call.Control.model services) ctx ctx)
  (environment : (Call.Control.model services).Environment)
  {Reference : Register} {History : Type} [Fintype History]
  (state : State ctx Reference (services.HiddenState × History))

private abbrev retainedWindowInverse :=
  liftedInverse (operations := BitWord.model) (services := services)
    (allowAllocation := true) ports

private abbrev RetainedBankLabel :=
  Store ctx × (services.HiddenState × ((History × reset.Path) × bank.Path))

private abbrev RetainedReadoutLabel :=
  Store ctx × (services.HiddenState ×
    (((History × reset.Path) × bank.Path) ×
      (retainedWindowInverse (services := services) ports).Path))

/-- The exact complete record contract used by both measured point-window implementations. -/
private def RetainedWindowMatrix
    (predicted : RetainedBankLabel (History := History) reset bank →
      HilbertOperator (ctx.register.prod Reference)) : Prop :=
  ∀ record : RetainedReadoutLabel (History := History) ports reset bank,
    (((reset.seq (bank.seq (retainedWindowInverse (services := services) ports))).execute
      environment Reference state).block (threeStepRecordEquiv record)).matrix =
      inverseReadoutMatrices (services := services) (Reference := Reference) ports predicted record

private lemma retained_window_from_nested
    (predicted : RetainedBankLabel (History := History) reset bank →
      HilbertOperator (ctx.register.prod Reference))
    (law : ∀ record : RetainedReadoutLabel (History := History) ports reset bank,
      (((retainedWindowInverse (services := services) ports).execute environment Reference
        (bank.execute environment Reference (reset.execute environment Reference state))).block
          record).matrix =
        inverseReadoutMatrices (services := services) (Reference := Reference) ports predicted
          record) :
    RetainedWindowMatrix ports reset bank environment state predicted := by
  intro record
  exact (three_step_block reset bank (retainedWindowInverse (services := services) ports)
    environment state record).trans (law record)

end RetainedWindow

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
