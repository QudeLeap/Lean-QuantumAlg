/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Sequence.Label
/-!
# Actual two-query source for division

The second query uses the Store returned by the first record. Preparation
changes the temporary normal-control flag, while the intrinsic arithmetic
source keeps both complete output operands and every untouched coordinate.
The control preparation and arithmetic source proofs are independent before
their equalities are composed.
-/
namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open MAU.Inversion.SharedEEA.Scanned
/-- Control preparation and the intrinsic operand readout compose on the same complete label. -/
private lemma prepared_source_of_eq {w : Nat} (curve : CurveSpec w)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (after : RuntimeBank.Prefix w) (flags : Frame.Controls)
    (preparation : prepareDivision stream width bounded after = normalFlip after)
    (source : Inversion.Readout.source (Nat.size_le.mpr curve.field.extendedWord.isLt)
      after.2.1 = divisionSource curve after flags) :
    Inversion.Readout.source (Nat.size_le.mpr curve.field.extendedWord.isLt)
        (prepareDivision stream width bounded after).2.1 =
      divisionSource curve after (flags.1, (!flags.2.1, flags.2.2)) := by
  have control := congrArg
    (fun label : RuntimeBank.Prefix w =>
      Inversion.Readout.source (Nat.size_le.mpr curve.field.extendedWord.isLt) label.2.1)
    preparation
  exact control.trans (normalFlip_source curve after flags source)

variable {ctx : RuntimeCtx .quantum} {w : Nat} (positive : Nat.lt 0 w) (stream : Fin 2)
  (highRemaining lowWidth : Nat) (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
  (fits : Nat.le (Nat.pow 2 lowWidth) w)
  (frame : TableFrame ctx w (Nat.pow 2 (Nat.succ (Nat.add highRemaining lowWidth))))
  (curve : CurveSpec w) (store : Store ctx)
  (point : ClassicalAlgorithms.EllipticCurve.Point curve)
  (tableValues : TableFrame.TableValue curve frame point store)
  (input numerator : Fin (Nat.pow 2 (Nat.succ w))) (flags : Frame.Controls)
  (address : Window.Address)
variable (firstBound :
  initialDigit stream (Nat.add highRemaining lowWidth) bounded
      (storedSeedInitial (w := w) curve input numerator flags address) = true →
    initialTarget 0 (storedSeedInitial (w := w) curve input numerator flags address) <
      curve.field.modulus)
  (secondBound :
  initialDigit stream (Nat.add highRemaining lowWidth) bounded
      (storedSeedInitial (w := w) curve input numerator flags address) = true →
    initialTarget 1 (storedSeedInitial (w := w) curve input numerator flags address) <
      curve.field.modulus)
  (selected : initialDigit stream (Nat.add highRemaining lowWidth) bounded
    (storedSeedInitial (w := w) curve input numerator flags address) = true)
variable {services : ClassicalOracleModel}
  (same : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (feedback : Window.Sampling.Storage.Frame ctx w (Nat.succ w) (Nat.pow 2 lowWidth))

include tableValues firstBound secondBound selected in
/-- The complete intrinsic input of the actual two-query record. -/
lemma runtimeFirstTwo_source
    (firstPath : runtimeQueryOutcome w (ctx := ctx) (services := services)
      stream highRemaining lowWidth bounded fits same (feedback.queryOutput (Nat.le_succ w))
      feedback.queryMask feedback.parity feedback.temporary) :
    let after := runtimeFirstTwoOutput w (ctx := ctx) (services := services)
      positive stream highRemaining lowWidth bounded fits same frame feedback store firstPath
      (storedSeedInitial (w := w) curve input numerator flags address)
    Inversion.Readout.source (Nat.size_le.mpr curve.field.extendedWord.isLt) after.2.1 =
      divisionSource (w := w) curve after flags := by
  intro after
  dsimp only [after]
  rw [runtimeFirstTwoOutput_eq (ctx := ctx) (services := services)]
  exact storedFirstTwo_source positive stream highRemaining lowWidth bounded fits
    frame curve store point tableValues input numerator flags address
    firstBound secondBound selected

/-- The complete two-query label read along the first actual measurement path. -/
def seededFirstTwoOutput
    (firstPath : runtimeQueryOutcome w (ctx := ctx) (services := services)
      stream highRemaining lowWidth bounded fits same (feedback.queryOutput (Nat.le_succ w))
      feedback.queryMask feedback.parity feedback.temporary) : RuntimeBank.Prefix w :=
  runtimeFirstTwoOutput w (ctx := ctx) (services := services)
    positive stream highRemaining lowWidth bounded fits same frame feedback store firstPath
    (storedSeedInitial (w := w) curve input numerator flags address)

/-- The intrinsic source after the actual enable and preparation steps. -/
def preparedDivisionSource
    (firstPath : runtimeQueryOutcome w (ctx := ctx) (services := services)
      stream highRemaining lowWidth bounded fits same (feedback.queryOutput (Nat.le_succ w))
      feedback.queryMask feedback.parity feedback.temporary) :
    ControlledResidentFrame.Data (Nat.size curve.field.modulus) :=
  Inversion.Readout.source (Nat.size_le.mpr curve.field.extendedWord.isLt)
    (prepareDivision stream (Nat.add highRemaining lowWidth) bounded
      (seededFirstTwoOutput positive stream highRemaining lowWidth bounded fits
        frame curve store input numerator flags address same feedback firstPath)).2.1

/-- The initial EEA source with the actual operands and toggled normal-control flag. -/
def initialDivisionSource
    (firstPath : runtimeQueryOutcome w (ctx := ctx) (services := services)
      stream highRemaining lowWidth bounded fits same (feedback.queryOutput (Nat.le_succ w))
      feedback.queryMask feedback.parity feedback.temporary) :
    ControlledResidentFrame.Data (Nat.size curve.field.modulus) :=
  divisionSource curve
    (seededFirstTwoOutput positive stream highRemaining lowWidth bounded fits
      frame curve store input numerator flags address same feedback firstPath)
    (flags.1, (!flags.2.1, flags.2.2))

include tableValues firstBound secondBound selected in
/-- Preparation supplies the complete initial EEA source for the same actual query path. -/
lemma preparedDivisionSource_eq_initial
    (firstPath : runtimeQueryOutcome w (ctx := ctx) (services := services)
      stream highRemaining lowWidth bounded fits same (feedback.queryOutput (Nat.le_succ w))
      feedback.queryMask feedback.parity feedback.temporary) :
    preparedDivisionSource positive stream highRemaining lowWidth bounded fits
      frame curve store input numerator flags address same feedback firstPath =
    initialDivisionSource positive stream highRemaining lowWidth bounded fits
      frame curve store input numerator flags address same feedback firstPath := by
  have preparation := runtimeFirstTwo_prepare w (ctx := ctx) (services := services)
    positive stream highRemaining lowWidth bounded fits same frame feedback store firstPath
    curve.field.modulus (Nat.size_le.mpr curve.field.extendedWord.isLt)
    input numerator flags address (RuntimeWorkspace.withModulus w curve.field.extendedWord)
    selected
  have source := runtimeFirstTwo_source positive stream highRemaining lowWidth bounded fits
    frame curve store point tableValues input numerator flags address
    firstBound secondBound selected same feedback firstPath
  exact prepared_source_of_eq curve stream (Nat.add highRemaining lowWidth) bounded
    (seededFirstTwoOutput positive stream highRemaining lowWidth bounded fits
      frame curve store input numerator flags address same feedback firstPath)
    flags preparation source

include tableValues firstBound secondBound selected in
/-- The normal-control flag of the prepared source is the toggled original flag. -/
lemma preparedDivisionSource_normal
    (firstPath : runtimeQueryOutcome w (ctx := ctx) (services := services)
      stream highRemaining lowWidth bounded fits same (feedback.queryOutput (Nat.le_succ w))
      feedback.queryMask feedback.parity feedback.temporary) :
    (preparedDivisionSource positive stream highRemaining lowWidth bounded fits
      frame curve store input numerator flags address same feedback firstPath).2.2.1 =
        !flags.2.1 := by
  have actual := preparedDivisionSource_eq_initial positive stream highRemaining lowWidth
    bounded fits frame curve store point tableValues input numerator flags address
    firstBound secondBound selected same feedback firstPath
  exact congrArg
    (fun source : ControlledResidentFrame.Data (Nat.size curve.field.modulus) =>
      source.2.2.1) actual

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
