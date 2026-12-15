/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.SourceInput

/-! # The prepared and saved source factors at the actual paired window cut -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private abbrev PairedWindowSource (totalBits : Nat) :=
  (Qubits totalBits).prod (Qubits totalBits)

private abbrev chronologicalCutCoordinates {totalBits : Nat} (capacity : Nat)
    (position : Fin (completedWindowCount totalBits)) :=
  pairedLabelEquiv totalBits _ (window_source_widths capacity position)

private abbrev chronologicalSourceAction (totalBits position : Nat) (Reference : Register) :=
  UnitaryOperator.prodTensor (chronologicalPreparation totalBits position)
    (1 : UnitaryOperator Reference)

private lemma chronological_cut_before {totalBits : Nat} (capacity : Nat)
    (position : Fin (completedWindowCount totalBits)) (Reference : Register) :
    let coordinates := chronologicalCutCoordinates capacity position
    let prepare := sourceFutureOperator (S := PairedWindowSource totalBits)
      (before := windowSourceStart position) (active := windowSourceWidth capacity position)
      (later := windowSourceLater position) coordinates
    UnitaryOperator.prodTensor prepare (1 : UnitaryOperator Reference) =
      chronologicalSourceAction totalBits position.val Reference :=
  congrArg (fun prepare => UnitaryOperator.prodTensor prepare (1 : UnitaryOperator Reference))
    (chronological_preparation_before capacity position)

private lemma chronological_cut_after {totalBits : Nat} (capacity : Nat)
    (position : Fin (completedWindowCount totalBits)) (Reference : Register) :
    let coordinates := chronologicalCutCoordinates capacity position
    let before := windowSourceStart position
    let active := windowSourceWidth capacity position
    let later := windowSourceLater position
    let partition := sourceSegmentPartition (S := PairedWindowSource totalBits)
      (before := before) (active := active) (later := later) coordinates
    savedSourceOperator partition (sourceSavedTail before later) Reference =
      chronologicalSourceAction totalBits (position.val + 1) Reference := by
  intro coordinates before active later partition
  have regroup := UnitaryOperator.unitaryOperator_reindex_trans
    (segmentPartition before active later).symm coordinates.symm
    (UnitaryOperator.prodTensor (1 : UnitaryOperator (Qubits active))
      (sourceSavedTail before later))
  have after := chronological_preparation_after capacity position
  exact congrArg (fun action => UnitaryOperator.prodTensor action (1 : UnitaryOperator Reference))
    (regroup.symm.trans after)

private def PairedZeroSupport {ctx : RuntimeCtx .quantum} {totalBits : Nat} {Reference : Register}
    {Record : Type} [Fintype Record] (state : State ctx ((PairedWindowSource totalBits).prod
      Reference) Record) : Prop :=
  ∀ record basis, basis.2.1 ≠ (0, 0) → (state.block record).matrix basis basis = 0

private lemma paired_source_future_zero {ctx : RuntimeCtx .quantum} {totalBits : Nat}
    (capacity : Nat) (position : Fin (completedWindowCount totalBits)) (Reference : Register)
    {Record : Type} [Fintype Record] (state : State ctx ((PairedWindowSource totalBits).prod
      Reference) Record) (zero : PairedZeroSupport state) :
    let before := windowSourceStart position
    let active := windowSourceWidth capacity position
    let later := windowSourceLater position
    FutureZeroSupported (S := PairedWindowSource totalBits) (Reference := Reference)
      (before := before) (active := active) (later := later)
      (chronologicalCutCoordinates capacity position) state := by
  intro before active later entry basis absent
  apply zero entry basis
  intro clear
  apply absent
  change futureZero before (active + later)
    (chronologicalCutCoordinates capacity position basis.2.1)
  rw [clear, window_sourcePairedLabel_zero]
  change ((prodEquiv (m := before) (n := active + later)).symm 0).2 = 0
  apply Fin.ext
  simp only [prodEquiv_symm_snd_val, Fin.val_zero, Nat.zero_mod]

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
