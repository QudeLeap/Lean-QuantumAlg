/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paired.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Paid.Row.Action
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Window

/-! # Typed views of the actual retained head bank, window ports, and zero-state domain -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular Window.Source
open ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private abbrev affineHeadRows (scalarWidth : Nat) :=
  Nat.mul 2 (Nat.succ (SmallOrder.Preparation.windowBaseCount scalarWidth))

private abbrev affineHeadHigh (capacity scalarWidth : Nat)
    (position : ChronologicalPosition scalarWidth) :=
  (@sparseIndex scalarWidth position).queryHighRemaining capacity

private abbrev affineHeadLow (capacity scalarWidth : Nat)
    (position : ChronologicalPosition scalarWidth) :=
  (@sparseIndex scalarWidth position).queryLowWidth capacity

private abbrev affineHeadActive (capacity scalarWidth : Nat)
    (p : ChronologicalPosition scalarWidth) :=
  seedActiveWidth (affineHeadHigh capacity scalarWidth p) (affineHeadLow capacity scalarWidth p)

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (position : ChronologicalPosition scalarWidth)

private def affine_head_bank_shape :
    BankScopeProgramData params capacity (affineHeadRows scalarWidth)
      (affineHeadHigh capacity scalarWidth position) (affineHeadLow capacity scalarWidth position)
      (chronologicalRetainedContext base capacity scalarWidth empty) :=
  currentBank base capacity scalarWidth empty params within odd nontrivial position

private def affine_head_ports_shape :
    Ports (chronologicalRetainedContext base capacity scalarWidth empty) (scalarWidth + 4)
      (affineHeadActive capacity scalarWidth position) :=
  currentPorts base capacity scalarWidth empty params within odd nontrivial position

private def affine_head_partition_shape :
    let total := Nat.add scalarWidth 4
    let start := @windowSourceStart total position
    let last := @windowSourceLater total position
    (PairedWindowSource total).Index ≃
      (Qubits (affineHeadActive capacity scalarWidth position)).Index ×
        (sourceSavedRegister start last).Index :=
  let total := Nat.add scalarWidth 4
  let coordinates := @chronologicalCutCoordinates total capacity position
  sourceSegmentPartition (S := PairedWindowSource total)
    (before := @windowSourceStart total position)
    (active := @windowSourceWidth total capacity position)
    (later := @windowSourceLater total position) coordinates

private lemma affine_head_zero_shape
    (services : ClassicalOracleModel) (Reference : Register)
    {History : Type} [Fintype History]
    (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
    (ready : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
      services Reference state position) :
    let ports := affine_head_ports_shape base capacity scalarWidth empty params within odd
      nontrivial position
    LivePaidHeadZero ports state :=
  ready

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
