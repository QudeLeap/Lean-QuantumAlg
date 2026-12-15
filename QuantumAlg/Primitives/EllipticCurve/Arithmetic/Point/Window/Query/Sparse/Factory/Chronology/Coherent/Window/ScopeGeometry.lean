/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Clear

/-! # Both paid classical scopes keep the exact placed measurement geometry -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma transported_window_digit {outer inner : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports outer total active)
    (transport : Transport outer inner) (same : outer.quantumLayout.wires =
      inner.quantumLayout.wires) (basis : outer.register.Index) :
    let copied := actualWindowPortsTransport ports transport same
    let lifted := basisOfEqualWires outer.quantumLayout inner.quantumLayout same basis
    (bankCoordinates copied.wires copied.qubits lifted).1 =
      (bankCoordinates ports.wires ports.qubits basis).1 := by
  intro copied lifted
  apply tupleCoordinates_injective active
  funext bit
  apply Fin.ext
  have inside := congrFun (bankCoordinates_values copied.wires copied.qubits lifted) bit
  have outside := congrFun (bankCoordinates_values ports.wires ports.qubits basis) bit
  have physical := basisOfEqualWires_value outer.quantumLayout inner.quantumLayout same
    basis (ports.wires bit)
  exact (congrArg Fin.val inside).trans (physical.trans (congrArg Fin.val outside).symm)

private lemma untouched_transport_position {Alpha Beta Index : Type}
    (move : Alpha ≃ Beta) (selected : Index → Alpha) (position : Beta)
    (absent : ¬ ∃ index, move (selected index) = position) :
    ¬ ∃ index, selected index = move.symm position := by
  rintro ⟨index, named⟩
  exact absent ⟨index, (congrArg move named).trans (move.apply_symm_apply position)⟩

private lemma same_transported_wire {leftCount rightCount : Nat}
    (old : QuantumLayout leftCount) (new : QuantumLayout rightCount)
    (same : old.wires = new.wires) (first second : old.Basis) (position : Fin leftCount)
    (read : first position = second position) :
    let move := positionsOfEqualWires old new same
    let lift := basisOfEqualWires old new same
    lift first (move position) = lift second (move position) := by
  intro move lift
  apply Fin.ext
  exact (basisOfEqualWires_value old new same first position).trans
    ((congrArg Fin.val read).trans (basisOfEqualWires_value old new same second position).symm)

private def transported_window_complement {outer inner : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports outer total active)
    (transport : Transport outer inner) (same : outer.quantumLayout.wires =
      inner.quantumLayout.wires) (first second : outer.register.Index)
    (unchanged : (bankCoordinates ports.wires ports.qubits first).2 =
      (bankCoordinates ports.wires ports.qubits second).2) :=
  let copied := actualWindowPortsTransport ports transport same
  let lifted := basisOfEqualWires outer.quantumLayout inner.quantumLayout same
  let move := positionsOfEqualWires outer.quantumLayout inner.quantumLayout same
  let coordinates := bankCoordinates_complement_eq_iff copied.wires copied.qubits
    (lifted first) (lifted second)
  PLift.up (coordinates.mpr (fun position outside => by
    let original := move.symm position
    have preserved : original ∉ (physicalBankEmbedding ports.wires).selection := fun found =>
      untouched_transport_position move ports.wires position (fun selected => outside
        ((physicalBankEmbedding_member copied.wires position).mpr selected))
        ((physicalBankEmbedding_member ports.wires original).mp found)
    have read := (bankCoordinates_complement_eq_iff ports.wires ports.qubits _ _).mp
      unchanged original preserved
    rw [← move.apply_symm_apply position]
    exact same_transported_wire outer.quantumLayout inner.quantumLayout same first second
      original read))

private lemma transported_window_clear {outer inner : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports outer total active)
    (transport : Transport outer inner) (same : outer.quantumLayout.wires =
      inner.quantumLayout.wires) (Reference : Register)
    (first last : outer.register.Index) (reference : Reference.Index)
    (zero : (bankCoordinates ports.wires ports.qubits last).1 = Partner.zeroBits active)
    (unchanged : (bankCoordinates ports.wires ports.qubits last).2 =
      (bankCoordinates ports.wires ports.qubits first).2) :
    let copied := actualWindowPortsTransport ports transport same
    let lifted := basisOfEqualWires outer.quantumLayout inner.quantumLayout same
    clearMeasuredDigit copied Reference (lifted first, reference) = (lifted last, reference) := by
  intro copied lifted
  exact clear_measured_digit_eq copied Reference (lifted first, reference) (lifted last)
    ((transported_window_digit ports transport same last).trans zero)
    (transported_window_complement ports transport same last first unchanged).down

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
