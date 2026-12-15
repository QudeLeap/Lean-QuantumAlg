/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.WordUpdate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Coordinates.Bounds
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Stages
import all QuantumAlg.Util.ResidueEncoding.Value
meta import QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Second.ProofTerm

/-! # Vertical difference from the second paid table column -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit.WindowLookup
open ClassicalAlgorithms.EllipticCurve (CurveSpec coordinateWord)
noncomputable section

/-- The complete original coordinate difference, computed in the same curve field. -/
private def secondDifferenceWord {capacity : Nat} (curve : CurveSpec capacity)
    (first selectedPoint : AffinePoint curve.curve) : Fin (2 ^ capacity) :=
  coordinateWord curve (first.y - selectedPoint.y)

/-- Read the complete second stored column at its nominal, generic address width. -/
private def secondRetainedWords {capacity width : Nat} {ctx : RuntimeCtx .quantum}
    (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
      (2 ^ (width + 1))) (store : Store ctx) :
    Bool → Fin (2 ^ width) → Fin (2 ^ capacity) :=
  @runtimeWordTable capacity width ctx
    (@ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.runtimeSource ctx
      capacity width table (1 : Fin 5)) store

private def secondBodyNumerator (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (words : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (initial : Raw capacity) : Fin (2 ^ capacity) :=
  Frame.numerator (queryStages params within stream highRemaining lowWidth bounded fits words 1
    initial).2.1.1

/-- The exact paid second column holds canonical residues at every original selector address. -/
private lemma second_stored_table_canonical (params : Arithmetic.Sparse.Parameters)
    {capacity width : Nat} {ctx : RuntimeCtx .quantum}
    (curve : CurveSpec capacity)
      (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
      (2 ^ (width + 1)))
    (point : ClassicalAlgorithms.EllipticCurve.Point curve) (store : Store ctx)
    (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
      curve table point store) :
    ∀ top row, (secondRetainedWords table store top row).val <
      Arithmetic.Sparse.modulus params := by
  intro top row
  exact (table.runtimeTableValue_canonical curve point store values 1 top row).trans_eq
    sameModulus.symm

private def secondSeedRaw (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address) :
    Raw capacity :=
  seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
    input numerator flags address

private def secondSelectorCoordinates {capacity : Nat} (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (initial : Raw capacity) : Bool × Fin (2 ^ (highRemaining + lowWidth)) :=
  selectorCoordinates (selector capacity stream (highRemaining + lowWidth) bounded) initial

/-- The whole numeric second-query proof uses only the abstract word table. -/
private lemma secondSeededNumeratorValue (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (words : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top row, (words top row).val < Arithmetic.Sparse.modulus params)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params) :
    let initial := secondSeedRaw params seedWithin input numerator flags address
    let coordinates := secondSelectorCoordinates stream highRemaining lowWidth bounded initial
    Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial = true →
      (@secondBodyNumerator params capacity within stream highRemaining lowWidth
        bounded fits words initial).val =
        ((words coordinates.1 coordinates.2).val + (Frame.numerator initial.1).val) %
          Arithmetic.Sparse.modulus params := by
  have ordinary : (1 : Fin 6).val ≠ 3 := by decide
  exact @seeded_query_target_numeric params capacity within stream highRemaining lowWidth bounded
    fits words canonical seedWithin input numerator flags address inputBound numeratorBound
    1 ordinary

private lemma secondSeededRawNumerator (modulus capacity : Nat)
    (seedWithin : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address) :
    Frame.numerator (seededQueryRaw modulus capacity seedWithin input numerator flags address).1 =
      numerator :=
  Inversion.Normal.Readout.seeded_numerator modulus capacity seedWithin input numerator flags

section

attribute [local irreducible] Arithmetic.Sparse.modulus

/-- Transport the seeded modular sum through the supplied exact stored-word equality. -/
private lemma secondSeededNumeratorOfSelectedRead (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (words : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top row, (words top row).val < Arithmetic.Sparse.modulus params)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator result : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    (fieldModulus : Nat) (sameModulus : Arithmetic.Sparse.modulus params = fieldModulus) :
    let initial := secondSeedRaw params seedWithin input numerator flags address
    let coordinates := secondSelectorCoordinates stream highRemaining lowWidth bounded initial
    ((words coordinates.1 coordinates.2).val + numerator.val) % fieldModulus = result.val →
    Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial = true →
    @secondBodyNumerator params capacity within stream highRemaining lowWidth bounded fits
    words initial =
      result := by
  intro initial coordinates stored active
  have numeric := @secondSeededNumeratorValue params capacity within stream highRemaining lowWidth
    bounded fits words canonical seedWithin input numerator flags address inputBound
    numeratorBound active
  exact originalSecondSelectedRead[secondBodyNumerator, Frame.numerator, Arithmetic.Sparse.modulus,
    secondSeededRawNumerator, fin_add_mod_value_chain][params, capacity, within, stream,
    highRemaining, lowWidth, bounded, fits, words, seedWithin, input, numerator, result, flags,
    address, fieldModulus, sameModulus, initial, coordinates, numeric, stored]

end

section SecondBodyDifference

attribute [local irreducible] Arithmetic.Sparse.modulus

variable (params : Arithmetic.Sparse.Parameters)
  {capacity : Nat}
  {ctx : RuntimeCtx .quantum}
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (stream : Fin 2)
  (highRemaining lowWidth : Nat)
  (bounded : highRemaining + lowWidth ≤ 15)
  (fits : 2 ^ lowWidth ≤ capacity)
  (curve : CurveSpec capacity)
  (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
  (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
        (2 ^ (highRemaining + lowWidth + 1)))
  (point : ClassicalAlgorithms.EllipticCurve.Point curve)
  (store : Store ctx)
  (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
        curve table point store)
  (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
  (inputX : Fin (2 ^ capacity))
  (inputBound : inputX.val < Arithmetic.Sparse.modulus params)
  (first selectedPoint : AffinePoint curve.curve)
  (flags : Frame.Controls)
  (address : Address)

include sameModulus values inputBound in
lemma original_second_body_difference :
    let initial := secondSeedRaw params seedWithin inputX (coordinateWord curve first.y)
      flags address
    let coordinates := secondSelectorCoordinates stream highRemaining lowWidth bounded initial
    selectedPoint.toMathlib = (RuntimeTable.index coordinates.1 coordinates.2).val • point →
    Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial = true →
    @secondBodyNumerator params capacity within stream highRemaining lowWidth bounded fits
        (@secondRetainedWords capacity (highRemaining + lowWidth) ctx table store) initial =
      secondDifferenceWord curve first selectedPoint := by
  intro initial coordinates represented active
  let words := @secondRetainedWords capacity (highRemaining + lowWidth) ctx table store
  let numerator := coordinateWord curve first.y
  let result := secondDifferenceWord curve first selectedPoint
  have canonical := @second_stored_table_canonical params capacity (highRemaining + lowWidth) ctx
    curve sameModulus table point store values
  have numeratorBound := @Query.Sparse.Coordinates.coordinate_bound capacity params curve
    sameModulus first.y
  have stored :=
    @original_stored_vertical_difference capacity (highRemaining + lowWidth) ctx curve
      table point store values coordinates.1 coordinates.2 first selectedPoint represented
  exact @secondSeededNumeratorOfSelectedRead params capacity within stream highRemaining lowWidth
    bounded fits words canonical seedWithin inputX numerator result flags address inputBound
    numeratorBound curve.field.modulus sameModulus stored active

end SecondBodyDifference

private def secondSeededNumeratorUpdate (modulus capacity : Nat)
    (within : modulus.size ≤ capacity) (input previous actual : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address) : Raw capacity :=
  let initial : Raw capacity := seededQueryRaw modulus capacity within input previous flags address
  let port := Window.resultWord (Nat.le_refl capacity) .numerator
  resultSetConstant port actual initial

-- Isolate the complete word write from the instantiated stored-read proposition.
private lemma secondSeededResult (modulus capacity : Nat)
    (within : modulus.size ≤ capacity) (input previous actual target : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address) (numeric : actual = target) :
    secondSeededNumeratorUpdate modulus capacity within input previous actual flags address =
      seededQueryRaw modulus capacity within input target flags address := by
  subst actual
  let suffix : Address × Extra capacity := (address, 0)
  exact originalSecondCall[Inversion.Normal.Readout.seeded_window_setNumerator][
    modulus, capacity, within, input, previous, flags, target, suffix]

section SecondBodyActualSource

attribute [local irreducible] Arithmetic.Sparse.modulus

variable (params : Arithmetic.Sparse.Parameters)
  {capacity : Nat}
  {ctx : RuntimeCtx .quantum}
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
        ctx.quantumLayout.wires)
  (stream : Fin 2)
  (highRemaining lowWidth : Nat)
  (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
  (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
  (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
        (Nat.pow 2 (highRemaining + lowWidth + 1)))
  (feedback : Sampling.Storage.Frame ctx capacity capacity (Nat.pow 2 lowWidth))
  (curve : CurveSpec capacity)
  (sameModulus : Arithmetic.Sparse.modulus params =
        curve.field.modulus)
  (point : ClassicalAlgorithms.EllipticCurve.Point curve)
  (store : Store ctx)
  (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
        curve table point store)
  (seedWithin : Nat.le (Arithmetic.Sparse.modulus params).size capacity)
  (inputX : Fin (Nat.pow 2 capacity))
  (inputBound : Nat.lt inputX.val (Arithmetic.Sparse.modulus params))
  (first selectedPoint : AffinePoint curve.curve)
  (flags : Frame.Controls)
  (address : Address)

include sameModulus values inputBound in
lemma original_second_result_raw :
    let initial : Raw capacity :=
      (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        inputX (coordinateWord curve first.y) flags address)
    let lookup := selector capacity stream (highRemaining + lowWidth) bounded
    let top := (selectorCoordinates lookup initial).1
    let row := (selectorCoordinates lookup initial).2
    selectedPoint.toMathlib = (RuntimeTable.index top row).val • point →
    Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial = true →
    (queryStages params within stream highRemaining lowWidth bounded fits
      (runtimeWordTable (capacity := capacity)
        (width := highRemaining + lowWidth)
        ((Query.Sparse.Sequence.allocatedInputs same stream bounded fits
            table feedback).parameters 1).source store) 1 initial).2.2 =
      (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        inputX (secondDifferenceWord curve first selectedPoint) flags address) := by
  intro initial lookup top row represented active
  have numeric := @original_second_body_difference params capacity ctx within stream
    highRemaining lowWidth bounded fits curve sameModulus table point store values seedWithin
    inputX inputBound first selectedPoint flags address represented active
  exact secondSeededResult (Arithmetic.Sparse.modulus params) capacity seedWithin inputX
    (coordinateWord curve first.y) _ _ flags address numeric

end SecondBodyActualSource

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
