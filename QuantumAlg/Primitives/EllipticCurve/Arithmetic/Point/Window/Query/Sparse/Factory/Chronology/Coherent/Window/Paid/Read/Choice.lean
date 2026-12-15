/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.ChosenRead

/-! # A chosen retained read and its exact division input travel together -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] raw_fed_bank_partition_blocks divisionInputShape

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low total start before later : Nat} {ctx : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low ctx)
  (fit : Nat.add start (seedActiveWidth high low) ≤ total) {S : Register}
  (coordinates : S.Index ≃
    (Qubits (Nat.add before (Nat.add (seedActiveWidth high low) later))).Index)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register) {History : Type}
  [historyFinite : Fintype History]
  (state : State (RetainedReadoutCtx ctx total) (Register.prod S Reference)
    (Prod services.HiddenState History))
  (clear : RetainedReadoutClear bank fit state)

private def WindowKeepsChosenRead (choice : ChosenDivisionRead bank total) : Prop :=
  let outer := RetainedReadoutCtx ctx total
  let ports := retainedWindowPorts bank total start fit
  let Entry := RetainedReadoutEntry ctx total services History
  let Mask := SparsePhaseOutcome bank total services
  let read := choice.retained
  let stores := @sparse_paid_phase_stores params capacity rowCount high low total start before
    later ctx bank fit S coordinates services environment spec Reference History historyFinite
    state clear
  let measured : Mask → Bits (seedActiveWidth high low) := Prod.snd
  let original : Entry → Store outer := Prod.fst
  let keeps := @PaidWindowKeepsSelectedRead Entry Mask outer total (seedActiveWidth high low)
    ports measured stores original
  @keeps _ read

private lemma actual_window_keeps_chosen_read (choice : ChosenDivisionRead bank total) :
    WindowKeepsChosenRead bank fit coordinates services environment spec Reference state
      clear choice := by
  rcases choice with ⟨selection, target, same⟩
  subst target
  exact @actual_window_keeps_original_division_inputs params capacity rowCount high low total
    start before later ctx bank fit S coordinates services environment spec Reference History
    historyFinite state clear selection

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
