/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Head.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.FeedBlocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Seed.Operator
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.SourceInput

/-! # The complete actual preparation has one retained record and one placed unitary column -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource
open ClassicalAlgorithms.Modular Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private structure ScopedUnitaryHead {Original Prepared : Type}
    [Fintype Original] [Fintype Prepared] {R S : Register}
    (source : ExecutionState Original R) where
  scope : R = S
  output : ExecutionState Prepared S
  record : Original → Prepared
  operator : UnitaryOperator S
  decide : DecidableEq Prepared
  actual : output = @ExecutionState.mapClassical Original Prepared _ _ S decide
    ((castScopeRegister scope source).applyUnitary (fun _ => operator)) record

private lemma scope_unitary_record
    {C D E : Type} [Fintype C] [Fintype D] [Fintype E] {R S : Register}
    (same : R = S) (input : ExecutionState C R) (prepared : ExecutionState D S)
    (output : ExecutionState E S) (operation : UnitaryOperator S)
    (record : C → D) (finished : D → E)
    {choosePrepared : DecidableEq D} {chooseFinished : DecidableEq E}
    (initial : prepared = @ExecutionState.mapClassical C D _ _ S choosePrepared
      (castScopeRegister same input) record)
    (actual : output = @ExecutionState.mapClassical D E _ _ S chooseFinished
      (prepared.applyUnitary (fun _ => operation)) finished) :
    output = @ExecutionState.mapClassical C E _ _ S chooseFinished
      ((castScopeRegister same input).applyUnitary (fun _ => operation)) (finished ∘ record) := by
  rw [actual, initial]
  have across := ExecutionState.applyUnitary_mapClassical_instances
    (first := choosePrepared) (result := choosePrepared) (castScopeRegister same input)
    record (fun _ => operation)
  exact (congrArg (fun prepared =>
    @ExecutionState.mapClassical D E _ _ S chooseFinished prepared finished) across).trans
    (@ExecutionState.executionState_mapClassical_comp C D _ _ S E _ choosePrepared chooseFinished
      ((castScopeRegister same input).applyUnitary (fun _ => operation)) record finished)

private def head_operator_of_laws
    {C D E : Type} [Fintype C] [Fintype D] [Fintype E] {R S : Register}
    {same : R = S} {input : ExecutionState C R} {prepared : ExecutionState D S}
    {output : ExecutionState E S} {operation : UnitaryOperator S}
    {record : C → D} {finished : D → E}
    {choosePrepared : DecidableEq D} {chooseFinished : DecidableEq E}
    (initial : prepared = @ExecutionState.mapClassical C D _ _ S choosePrepared
      (castScopeRegister same input) record)
    (actual : output = @ExecutionState.mapClassical D E _ _ S chooseFinished
      (prepared.applyUnitary (fun _ => operation)) finished) :
    { head : ScopedUnitaryHead (Prepared := E) (S := S) input //
      head.operator = operation } :=
  ⟨{ scope := same
     output := output
     record := finished ∘ record
     operator := operation
     decide := chooseFinished
     actual := scope_unitary_record same input prepared output operation record finished initial
       actual }, rfl⟩

private def actual_supported_fed_head_data
    {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low totalBits : Nat}
    {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer totalBits (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S Rest : Register}
    (partition : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state) :=
  let reset := actualWindowResetCode ports scratch services
  let resetState := reset.execute environment (S.prod Reference) state
  let paid := bank.commonTerminalPaidState services environment (S.prod Reference) resetState
  let prepared := feedbackTerminalInput capacity low (S.prod Reference) paid
  let domain := (supported_paid_head_record bank ports scratch services environment spec
    (S.prod Reference) state clear).down
  let physical := (bankTerminalColumnData bank).physical
  let moved := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let executed := (seed_and_feed_record_matrix physical moved partition environment
    Reference prepared).down
  let operator := nativeSeedFeedOperator physical moved partition environment Reference
  head_operator_of_laws (operation := operator) domain executed

private def actual_supported_fed_head_operator
    {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low totalBits : Nat}
    {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer totalBits (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S Rest : Register}
    (partition : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state) :=
  (actual_supported_fed_head_data bank ports scratch partition services environment spec Reference
    state clear).val

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
