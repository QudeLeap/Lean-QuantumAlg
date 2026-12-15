/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Source.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Source

/-! # Reference support at the genuine paid bank Source input -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables ClassicalAlgorithms.Modular

namespace Query.Sparse.Source

/-- The same two real allocation sources and paid table preserve the existing reference support. -/
private lemma actual_paid_table_feedback_reference_supported
    {outer : RuntimeCtx .quantum} {capacity window : Nat}
    (tableShapes feedbackShapes : List CShape)
    (table : TableFrame
      (AllocationSource.terminalFrameFrom (Transport.id outer) rfl tableShapes).1
      capacity (2 ^ window))
    (spec : ModulusSpec capacity) (services : ClassicalOracleModel)
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History))
    (allowed : Reference.Index → Prop)
    (supported : ∀ record basis, ¬allowed basis.2 →
      (state.block record).matrix basis basis = 0) :
    let frame := AllocationSource.terminalFrameFrom (Transport.id outer) rfl tableShapes
    let initial := AllocationSource.terminalStateFrom (Transport.id outer) rfl Reference
      tableShapes state
    let built := (table.runtimeCircuit (model := Call.Control.model services)).execute
      environment Reference initial
    let current := AllocationSource.terminalStateFrom (Transport.id frame.1) rfl Reference
      feedbackShapes built
    ∀ record basis, ¬allowed basis.2 → (current.block record).matrix basis basis = 0 := by
  intro frame initial built current
  have allocated := actual_terminal_state_reference_supported tableShapes Reference state allowed
    supported
  have paid := actual_runtime_table_reference_supported table spec services environment Reference
    initial allowed allocated
  exact actual_terminal_state_reference_supported feedbackShapes Reference built allowed paid

/-- The actual six-field Source descriptor retains every absent original reference coordinate. -/
private lemma actual_bank_seed_input_reference_supported
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {outer : RuntimeCtx .quantum}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History))
    (allowed : Reference.Index → Prop)
    (supported : ∀ record basis, ¬allowed basis.2 →
      (state.block record).matrix basis basis = 0) :
    let source := actualBankSeedHSource data services environment Reference state
    ∀ record basis, ¬allowed basis.2 → (source.state.block record).matrix basis basis = 0 := by
  intro source
  let table := Sequence.terminalTableFrame outer capacity highRemaining lowWidth
  let spec : ModulusSpec capacity :=
    { modulus := Arithmetic.Sparse.modulus params
      two_le := by have bound := data.nontrivial; omega
      le_capacity := (Nat.le_of_lt (Arithmetic.Sparse.modulus_lt_capacity params)).trans
        (Nat.pow_le_pow_right (by decide) data.within) }
  have paid := actual_paid_table_feedback_reference_supported (outer := outer)
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))
    (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth))
    (Sequence.bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
      data.frame data.row table.2) spec services environment Reference state allowed supported
  exact paid

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
