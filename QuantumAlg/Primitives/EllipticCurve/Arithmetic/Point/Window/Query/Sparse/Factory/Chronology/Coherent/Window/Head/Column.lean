/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Head.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Head.Operator
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Seed.Operator
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Bank.Basis
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Fed.Label
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.PlacedInput
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.PhaseColumn

/-! # The checked raw head places the original affine ket and selects its actual digit -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource ClassicalAlgorithms.Modular
open Query.Sparse.Sequence ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma act_on_rebased_ket {R : Register}
    (constructed original : UnitaryOperator R) (expected written : R.Index)
    (operation : constructed = original) (label : expected = written) (fed : R.Index)
    (actual : original.applyVec (NormalizedVector.ket written : HilbertVector R) =
      (NormalizedVector.ket fed : HilbertVector R)) :
    PointColumnAction constructed expected fed 1 := by
  unfold PointColumnAction
  rw [operation, label, one_smul]
  exact actual

private def rebase_scoped_head_column {Original Prepared : Type}
    [Fintype Original] [Fintype Prepared] {Outer Inner : Register}
    {state : ExecutionState Original Outer} {native : UnitaryOperator Inner}
    (certified : { head : ScopedUnitaryHead (Prepared := Prepared) (S := Inner) state //
      head.operator = native })
    (expected : Outer.Index) {written : Inner.Index}
    (label : cast (congrArg Register.Index certified.val.scope) expected = written)
    (fed : Inner.Index)
    (actual : native.applyVec (NormalizedVector.ket written : HilbertVector Inner) =
      (NormalizedVector.ket fed : HilbertVector Inner)) :=
  PLift.up (act_on_rebased_ket certified.val.operator native _ written certified.property
    label fed actual)

private def raw_fed_head_ket {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S Rest : Register}
    (partition : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
    (input numerator : Fin (2 ^ capacity)) (reference : (S.prod Reference).Index) :=
  let physical := (bankTerminalColumnData bank).physical
  let moved := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let raw := clearedPointLabel input numerator
  let Ref := S.prod Reference
  let certified := actual_supported_fed_head_data bank ports scratch partition services
    environment spec Reference state clear
  let head := certified.val
  let basis := (bank_source_basis_lift bank services Ref raw reference head.scope).down
  let start := bank_source_basis bank Ref raw reference
  let picked := fedClearedHeadBasis physical moved partition Reference input numerator reference
  let convert := rebase_scoped_head_column certified start basis
  convert picked (native_fed_cleared_head_action physical moved partition environment
    Reference input numerator reference)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
