/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Native.Geometry

/-! # The measured bank releases the original next affine label with the same reference -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalRoutines.EllipticCurve Window.Source
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma clear_cast_terminal {Before After : Register}
    (scope : Before = After) (clear : After.Index → After.Index) (next : After.Index)
    (inside : After.Index) (outside : Before.Index)
    (emits : clear next = inside)
    (placed : cast (congrArg Register.Index scope) outside = inside) :
    clear next = cast (congrArg Register.Index scope) outside :=
  emits.trans placed.symm

private def OriginalAffineEgress {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (Reference : Register)
    (scope : outer.register.prod Reference =
      (sparseSeededContext outer capacity high low).register.prod Reference)
    (fed next : ((sparseSeededContext outer capacity high low).register.prod Reference).Index)
    (raw : Raw capacity) : Prop :=
  let moved := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let outerNext := cast (congrArg Register.Index scope.symm) next
  (bankCoordinates ports.wires ports.qubits outerNext.1).1 =
      (bankCoordinates moved.wires moved.qubits fed.1).1 ∧
    clearMeasuredDigit ports Reference outerNext = bank_source_basis bank Reference raw fed.2

private def OriginalNativeEgress {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (Reference : Register)
    (fed next : ((sparseSeededContext outer capacity high low).register.prod Reference).Index)
    (words : Fin (Nat.pow 2 capacity) × Fin (Nat.pow 2 capacity)) : Prop :=
  let moved := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let physical := (bankTerminalColumnData bank).physical
  let Inner := (sparseSeededContext outer capacity high low).register.prod Reference
  let digit (entry : Inner.Index) :=
    (bankCoordinates moved.wires moved.qubits entry.1).1
  let cleared := Seed.basis physical (clearedPointLabel words.1 words.2)
  MeasuredSuccessorGeometry digit (clearMeasuredDigit moved Reference) fed next (cleared, fed.2)

private lemma move_original_affine_egress
    {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low total : Nat}
    {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (services : ClassicalOracleModel) (Reference : Register)
    (scope : outer.register.prod Reference =
      (sparseSeededContext outer capacity high low).register.prod Reference)
    (fed next : ((sparseSeededContext outer capacity high low).register.prod Reference).Index)
    (words : Fin (Nat.pow 2 capacity) × Fin (Nat.pow 2 capacity))
    (law : OriginalNativeEgress bank ports Reference fed next words) :
    OriginalAffineEgress bank ports Reference scope fed next
      (clearedPointLabel words.1 words.2) := by
  let raw := clearedPointLabel words.1 words.2
  let entered := (bank_source_basis_lift bank services Reference raw fed.2 scope).down
  let move := arithmetic_successor_lexical_egress bank ports services Reference scope fed next raw
  let cleared := clear_cast_terminal scope _ next _ _ law.cleared entered
  exact (move law.sameDigit cleared).down

private lemma release_original_affine_geometry
    {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low total scalarWidth : Nat}
    {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (positions : ∀ bit, ports.wires bit = commonWindowWire bank bit)
    (services : ClassicalOracleModel) (Reference : Register)
    (scope : outer.register.prod Reference =
      (sparseSeededContext outer capacity high low).register.prod Reference)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (fed : ((sparseSeededContext outer capacity high low).register.prod Reference).Index)
    (input numerator : Fin (2 ^ capacity))
    (compatible :
      let moved := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
      SamePlacedSeedComplement (bankTerminalColumnData bank).physical moved input numerator
        fed.1) :
    let words := next_original_affine_words witness offset branch position
    let next := chronologicalPointSuccessor (bankTerminalColumnData bank).physical witness offset
      branch position Reference fed
    OriginalAffineEgress bank ports Reference scope fed next
      (clearedPointLabel words.1 words.2) := by
  let words := next_original_affine_words witness offset branch position
  let next := chronologicalPointSuccessor (bankTerminalColumnData bank).physical witness offset
    branch position Reference fed
  let actual := arithmetic_successor_at_paid_scope bank ports positions witness offset branch
    position Reference fed input numerator compatible
  have native : OriginalNativeEgress bank ports Reference fed next words := actual.down
  exact move_original_affine_egress bank ports services Reference scope fed next words native

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
