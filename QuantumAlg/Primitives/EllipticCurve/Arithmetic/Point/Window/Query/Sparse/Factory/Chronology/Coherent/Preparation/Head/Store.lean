/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.ZeroRecord
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Head.Operator
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.WorkspaceRecord
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.TableRecord

/-! # The complete actual paid head Store has the original reset, table and feedback record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve.WindowTables ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low : Nat}
  {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity)

private abbrev headTableShapes (capacity high low : Nat) :=
  Outer.tableShapes capacity (Nat.pow 2 (Nat.add (Nat.add high low) 1))

private abbrev headFeedbackShapes (capacity low : Nat) :=
  Sampling.Storage.shapes (Sampling.Storage.MaskLayout.shared capacity) (Nat.pow 2 low)

private def paid_feedback_store (afterReset : Store outer)
    (hiddenState : services.HiddenState) :=
  let shapes := headTableShapes capacity high low
  let opened := terminalWorkspaceStore (Transport.id outer) rfl shapes afterReset
  let paid := (paidChronologicalTableRecord bank services environment spec (opened,
    hiddenState)).1.1
  terminalWorkspaceStore (Transport.id _) rfl (headFeedbackShapes capacity low) paid

private def prepared_head_record_store {total : Nat}
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) (store : Store outer)
    (hiddenState : services.HiddenState) :=
  let afterReset := (chronologicalZeroResetRecord ports scratch services store).1
  paid_feedback_store bank services environment spec afterReset hiddenState

private def actual_head_store {total : Nat} {S Rest : Register}
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2))
    (partition : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
    (entry : Store outer × (services.HiddenState × History)) :=
  let head := actual_supported_fed_head_operator bank ports scratch partition services
    environment spec Reference state clear
  let store := prepared_head_record_store bank services environment spec ports scratch entry.1
    entry.2.1
  PLift.up (show (head.record entry).1 = store from rfl)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
