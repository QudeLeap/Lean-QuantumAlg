/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.StoredInput
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Store
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Boundary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Storage
/-!
# Complete labels of the actual two-query record
The second label reads its column from the Store returned by the first
record. The full surrounding state is retained. Control preparation does not require
a curve-table interpretation or arithmetic bounds on the payload.
-/
namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup
open ClassicalRoutines.EllipticCurve.WindowTables
/-- The complete label of the actual enable followed by division preparation. -/
def prepareDivision {w : Nat} (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : RuntimeBank.Prefix w) : RuntimeBank.Prefix w :=
  (state.1, Window.Control.prepareStep (w + 1) stream width bounded
    (Window.Enable.step (w + 1) stream width bounded state.2))
/-- Flip the actual temporary N system while retaining the rest of the runtime label. -/
def normalFlip {w : Nat} (state : RuntimeBank.Prefix w) : RuntimeBank.Prefix w :=
  (state.1, (Window.Control.normalBit (w + 1)).flip state.2)
private lemma prepare_active {w : Nat} (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (initial after : RuntimeBank.Prefix w)
    (sameMetadata : metadata after = metadata initial)
    (initialClean : Window.CleanSelectorPool initial.2)
    (selected : Window.Control.digitEnabled (w + 1) stream width bounded initial.2 = true) :
    prepareDivision stream width bounded after = normalFlip after := by
  have clean := cleanSelector_of_metadata_eq after initial sameMetadata initialClean
  have digit := (digitEnabled_of_metadata_eq stream width bounded after initial sameMetadata).trans
    selected
  have actual := congrArg (fun state : Window.Raw (w + 1) => (after.1, state))
    (Window.Control.prepare_after_enable (w + 1) stream width bounded after.2 clean)
  rw [digit] at actual
  exact actual
variable (w : Nat) {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (positive : Nat.lt 0 w) (stream : Fin 2) (highRemaining lowWidth : Nat)
  (bounded : Nat.le (Nat.add highRemaining lowWidth) 15) (fits : Nat.le (Nat.pow 2 lowWidth) w)
  (same : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (frame : TableFrame ctx w (Nat.pow 2 (Nat.succ (Nat.add highRemaining lowWidth))))
  (feedback : Window.Sampling.Storage.Frame ctx w (Nat.succ w) (Nat.pow 2 lowWidth))
/-- Both actual query labels, using the Store of the first real record in the second query. -/
def runtimeFirstTwoOutput (store : Store ctx)
    (path : runtimeQueryOutcome w (ctx := ctx) (services := services)
      stream highRemaining lowWidth bounded fits same (feedback.queryOutput (Nat.le_succ w))
      feedback.queryMask feedback.parity feedback.temporary)
    (initial : RuntimeBank.Prefix w) : RuntimeBank.Prefix w :=
  let returned := recordStore w (ctx := ctx) (services := services)
    stream highRemaining lowWidth bounded fits same frame.arrays
    (feedback.queryOutput (Nat.le_succ w)) feedback.queryMask feedback.parity feedback.temporary
    0 store path
  firstTwoOutput w positive stream highRemaining lowWidth bounded fits
    (storedColumn frame store 0) (storedColumn frame returned 1) initial
/-- Preserving the two table reads determines the same full label, without equating Stores. -/
lemma runtimeFirstTwoOutput_eq (store : Store ctx)
    (path : runtimeQueryOutcome w (ctx := ctx) (services := services)
      stream highRemaining lowWidth bounded fits same (feedback.queryOutput (Nat.le_succ w))
      feedback.queryMask feedback.parity feedback.temporary)
    (initial : RuntimeBank.Prefix w) :
    runtimeFirstTwoOutput w (ctx := ctx) (services := services)
      positive stream highRemaining lowWidth bounded fits same
        frame feedback store path initial =
      firstTwoOutput w positive stream highRemaining lowWidth bounded fits
        (storedColumn frame store 0) (storedColumn frame store 1) initial := by
  have vertical := record_tableColumn w (ctx := ctx) (services := services)
    stream highRemaining lowWidth bounded fits same frame.arrays
    (feedback.queryOutput (Nat.le_succ w)) feedback.queryMask feedback.parity feedback.temporary
    0 (Window.QueryColumns.column 1) store path
  exact congrArg (fun column => firstTwoOutput w positive stream highRemaining lowWidth bounded fits
    (storedColumn frame store 0) column initial) vertical
variable (store : Store ctx)
  (path : runtimeQueryOutcome w (ctx := ctx) (services := services)
    stream highRemaining lowWidth bounded fits same (feedback.queryOutput (Nat.le_succ w))
    feedback.queryMask feedback.parity feedback.temporary)
  (modulus : Nat) (within : Nat.le (Nat.size modulus) (Nat.succ w))
  (input numerator : Fin (Nat.pow 2 (Nat.succ w))) (flags : Frame.Controls)
  (address : Window.Address)
  (workspace : RuntimeWorkspace.Data w)
private lemma firstTwo_metadata (initial : RuntimeBank.Prefix w) :
    metadata (runtimeFirstTwoOutput w (ctx := ctx) (services := services)
      positive stream highRemaining lowWidth bounded fits same frame feedback store path initial) =
      metadata initial :=
  (congrArg metadata (runtimeFirstTwoOutput_eq w (ctx := ctx) (services := services)
    positive stream highRemaining lowWidth bounded fits same frame feedback store
      path initial)).trans
    (firstTwoOutput_metadata w positive stream highRemaining lowWidth bounded fits
      (storedColumn frame store 0) (storedColumn frame store 1) initial)

/-- The active preparation is the actual N flip on the same complete two-query output. -/
lemma runtimeFirstTwo_prepare
    (selected : Window.Control.digitEnabled (Nat.succ w) stream (Nat.add highRemaining lowWidth)
      bounded (Inversion.Normal.Readout.seeded modulus (Nat.succ w) within input numerator flags,
        (address, 0)) = true) :
    let initial : RuntimeBank.Prefix w := (workspace,
      (Inversion.Normal.Readout.seeded modulus (Nat.succ w) within input numerator flags,
        (address, 0)))
    let after := runtimeFirstTwoOutput w (ctx := ctx) (services := services)
      positive stream highRemaining lowWidth bounded fits
      same frame feedback store path initial
    prepareDivision stream (Nat.add highRemaining lowWidth) bounded after = normalFlip after := by
  intro initial after
  exact prepare_active stream (Nat.add highRemaining lowWidth) bounded initial after
    (firstTwo_metadata w (ctx := ctx) (services := services) positive stream
      highRemaining lowWidth bounded fits same frame feedback store path initial)
    ⟨Inversion.Normal.Readout.seeded_cleanPool modulus (Nat.succ w) within
      input numerator flags, rfl⟩ selected
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
