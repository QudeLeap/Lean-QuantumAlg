/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Allocation
import all QuantumAlg.Core.Execution.Instrument.Identity

/-! # Identity and feedback placements for an arbitrary supplied column and table -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit EncodedBit.WindowLookup ClassicalWorkspace
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source

/-- The complete actual matrix family of the same common child at its identity placement. -/
private def pointCommonIdentityActualBlocks {params : Arithmetic.Sparse.Parameters}
    {capacity highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    {bounded : _root_.Nat.le (_root_.Nat.add highRemaining lowWidth) 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} {Reference : Register} {History : Type} [Fintype History]
    (source : SeedHExecutionSource params capacity ctx services Reference History) :=
  fun returned =>
    (((Circuit.embed (allowAllocation := true)
      (ContextEmbedding.identity (kind := (Call.Control.model services).kind) ctx)
      (data.commonChainCode (services := services))).execute source.environment Reference
        source.state).block returned).matrix

/-- The actual common child and its identity placement retain the complete same matrix family. -/
private lemma point_common_identity_actual {params : Arithmetic.Sparse.Parameters}
    {capacity highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    {bounded : _root_.Nat.le (_root_.Nat.add highRemaining lowWidth) 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} {Reference : Register} {History : Type} [Fintype History]
    (source : SeedHExecutionSource params capacity ctx services Reference History) :
    pointCommonIdentityActualBlocks data source =
      Instrument.CQ.identityEmbedBlocks (allowAllocation := true)
        (data.commonChainCode (services := services)) Reference
        (pointSeedHCommonActualBlocks data source) := by
  exact Instrument.CQ.execute_blocks_identity_embed (allowAllocation := true)
    (data.commonChainCode (services := services)) source.environment Reference source.state
    (pointSeedHCommonActualBlocks data source) rfl

/-- Carry an already established complete matrix family through the actual identity embedding. -/
private lemma point_common_identity_actual_of_density {params : Arithmetic.Sparse.Parameters}
    {capacity highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    {bounded : _root_.Nat.le (_root_.Nat.add highRemaining lowWidth) 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} {Reference : Register} {History : Type} [Fintype History]
    (source : SeedHExecutionSource params capacity ctx services Reference History)
    {matrices : (Store ctx × (services.HiddenState ×
      (History × (data.commonChainCode (services := services)).Path))) →
        HilbertOperator (ctx.register.prod Reference)}
    (density : pointSeedHCommonActualBlocks data source = matrices) :
    pointCommonIdentityActualBlocks data source =
      Instrument.CQ.identityEmbedBlocks (allowAllocation := true)
        (data.commonChainCode (services := services)) Reference matrices := by
  exact Instrument.CQ.execute_blocks_identity_embed (allowAllocation := true)
    (data.commonChainCode (services := services)) source.environment Reference source.state
    matrices density

/-- Matrix fibers of the exact terminal chosen by the feedback allocator. -/
private abbrev feedbackSourceBlocks
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {outer tableCtx : RuntimeCtx .quantum}
    (bank : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (services : ClassicalOracleModel)
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (Sequence.terminalFeedbackFrame tableCtx capacity lowWidth).1 Reference
      (services.HiddenState × History)) :
    CircuitBlocks (bank.commonFeedbackTerminalCode services table) Reference History :=
  fun returned =>
    (((bank.commonFeedbackTerminalCode services table).execute environment Reference
      state).block returned).matrix

private abbrev feedbackTerminalStart {tableCtx : RuntimeCtx .quantum} (capacity lowWidth : Nat)
    (services : ClassicalOracleModel) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State tableCtx Reference (services.HiddenState × History)) :
    State (Sequence.terminalFeedbackFrame tableCtx capacity lowWidth).1 Reference
      (services.HiddenState × History) :=
  AllocationSource.terminalStateFrom (Transport.id tableCtx)
    (rfl : @RuntimeCtx.quantumWires (Call.Control.model services).kind tableCtx =
      @RuntimeCtx.quantumWires (Call.Control.model services).kind tableCtx)
    Reference (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth)) state

/-- The real terminal density supplies the full actual feedback scope and its lexical pop. -/
private lemma point_common_feedback_scope_of_terminal
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {outer tableCtx : RuntimeCtx .quantum}
    (bank : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (services : ClassicalOracleModel)
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State tableCtx Reference (services.HiddenState × History))
    (matrices : CircuitBlocks (bank.commonFeedbackTerminalCode services table) Reference History)
    (completed : feedbackSourceBlocks bank services table environment Reference
      (feedbackTerminalStart capacity lowWidth services Reference state) = matrices) :
    (fun returned =>
      (((bank.commonFeedbackScopeCode services table).execute environment Reference state).block
        returned).matrix) =
      bank.commonPopFeedbackTerminalMatrices services table Reference History matrices := by
  cases completed
  have actual := bank.common_feedback_scope_execute_eq_pop_terminal services table environment
    Reference state
  with_reducible_and_instances exact actual


/-- A genuine terminal Source for the same table state determines the complete lexical pop. -/
private lemma point_common_feedback_scope_of_actual_source
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {outer tableCtx : RuntimeCtx .quantum}
    (bank : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (services : ClassicalOracleModel)
    (table : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State tableCtx Reference (services.HiddenState × History))
    (sourceEnvironment : (Call.Control.model services).Environment)
    (sourceState : State (Sequence.terminalFeedbackFrame tableCtx capacity lowWidth).1 Reference
      (services.HiddenState × History))
    (sameEnvironment : sourceEnvironment = environment)
    (sameState : sourceState = feedbackTerminalStart capacity lowWidth services Reference state) :
    (fun returned =>
      (((bank.commonFeedbackScopeCode services table).execute environment Reference state).block
        returned).matrix) =
      bank.commonPopFeedbackTerminalMatrices services table Reference History
        (feedbackSourceBlocks bank services table sourceEnvironment Reference sourceState) := by
  have sameMatrices := congrArg₂
    (fun env current => feedbackSourceBlocks bank services table env Reference current)
    sameEnvironment.symm sameState.symm
  exact point_common_feedback_scope_of_terminal bank services table environment Reference
    state (feedbackSourceBlocks bank services table sourceEnvironment Reference sourceState)
    sameMatrices

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
