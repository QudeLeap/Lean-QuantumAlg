/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.Saved.State
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Record.Lift

/-! # The actual inverse readout on complete saved bank records -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Sequence.BankScopeProgramData

open Execution
open QuantumFourierTransform.Semiclassical
open QuantumFourierTransform.Semiclassical.Window
open scoped BigOperators

noncomputable section

local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

private def recordedReadoutMatrices
    {R : Register} {Original Outcome Result : Type} [Fintype Original] [Fintype Outcome]
    (retained : Original → Outcome → Result)
    (operator : Original → Outcome → HilbertOperator R)
    (blocks : Original → HilbertOperator R) (result : Result) : HilbertOperator R :=
  ∑ original, ∑ outcome,
    if retained original outcome = result then
      operator original outcome * blocks original * (operator original outcome).conjTranspose
    else 0

private def inverseReadoutMatrices {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    {services : ClassicalOracleModel} {Reference : Register} {History : Type} [Fintype History]
    (ports : Ports ctx totalBits active)
    (blocks : Store ctx × (services.HiddenState × History) →
      HilbertOperator (ctx.register.prod Reference))
    (result : Store ctx × (services.HiddenState × (History ×
      (liftedInverse (operations := BitWord.model) (services := services)
        (allowAllocation := true) ports).Path))) : HilbertOperator (ctx.register.prod Reference) :=
  let record := inverseStoreRecord (operations := BitWord.model) (services := services) ports
  recordedReadoutMatrices (R := ctx.register.prod Reference)
    (Instrument.retainedRecord record)
    (fun original outcome => sourceWindowKraus ports Reference original.1 outcome)
    blocks result


private lemma inverse_readout_matrix {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    {services : ClassicalOracleModel} {Reference : Register} {History : Type} [Fintype History]
    (ports : Ports ctx totalBits active) (environment : (Call.Control.model services).Environment)
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState × (History ×
      (liftedInverse (operations := BitWord.model) (services := services)
        (allowAllocation := true) ports).Path))) :
    let readout := liftedInverse (operations := BitWord.model) (services := services)
      (allowAllocation := true) ports
    ((readout.execute environment Reference state).block result).matrix =
      inverseReadoutMatrices (services := services) (Reference := Reference)
        ports (fun record => (state.block record).matrix) result := by
  intro readout
  refine (window_liftedInverse_source_record_matrix (operations := BitWord.model)
    (allowAllocation := true) ports environment Reference state result).trans ?_
  dsimp only [inverseReadoutMatrices, recordedReadoutMatrices]

private def InverseReadoutMatrixEq {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    {services : ClassicalOracleModel} {Reference : Register} {History : Type} [Fintype History]
    (ports : Ports ctx totalBits active) (environment : (Call.Control.model services).Environment)
    (actual predicted : State ctx Reference (services.HiddenState × History)) : Prop :=
  let readout := liftedInverse (operations := BitWord.model) (services := services)
    (allowAllocation := true) ports
  ∀ record : Store ctx × (services.HiddenState × (History × readout.Path)),
    ((readout.execute environment Reference actual).block record).matrix =
      inverseReadoutMatrices (services := services) (Reference := Reference)
        ports (fun key => (predicted.block key).matrix) record

private lemma inverse_readout_matrix_of_state_eq
    {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    {services : ClassicalOracleModel} {Reference : Register} {History : Type} [Fintype History]
    (ports : Ports ctx totalBits active) (environment : (Call.Control.model services).Environment)
    (actual predicted : State ctx Reference (services.HiddenState × History))
    (same : actual = predicted) : InverseReadoutMatrixEq ports environment actual predicted := by
  subst actual
  intro record
  exact inverse_readout_matrix ports environment predicted record

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount highRemaining lowWidth totalBits active : Nat}
  {outer : RuntimeCtx .quantum} {S Rest : Register}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register)
  (partition : S.Index ≃ (Qubits (highRemaining + lowWidth + 1)).Index × Rest.Index)
  (tail : UnitaryOperator Rest) {History : Type} [Fintype History]
  (state : State outer (S.prod Reference) (services.HiddenState × History))

/-- The actual inverse readout uses the same measured outcome on both sides of each
matrix block of the saved bank. The block retains the complete original record and Reference. -/
lemma native_saved_bank_inverse_record_matrix (ports : Ports outer totalBits active) :
    InverseReadoutMatrixEq (services := services) (Reference := S.prod Reference)
      ports environment
      (data.savedNativeBankRun services environment Reference partition tail state)
      (data.savedCommonWindowRun services environment Reference partition tail state) :=
  inverse_readout_matrix_of_state_eq ports environment _ _
    (data.common_boundary_run_native_saved services environment Reference partition tail state)

end

end Query.Sparse.Sequence.BankScopeProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
