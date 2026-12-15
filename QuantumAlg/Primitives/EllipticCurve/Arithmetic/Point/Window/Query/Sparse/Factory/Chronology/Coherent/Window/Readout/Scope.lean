/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.ScopeGeometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Column

/-! # The physically measured outer digit is the same one selected inside the workspace -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma transported_clear_commutes {outer inner : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports outer total active)
    (transport : Transport outer inner) (same : outer.quantumLayout.wires =
      inner.quantumLayout.wires) (Reference : Register)
    (before : (outer.register.prod Reference).Index) :
    let moved := actualWindowPortsTransport ports transport same
    let lift := (basisOfEqualWires outer.quantumLayout inner.quantumLayout same).prodCongr
      (Equiv.refl Reference.Index)
    clearMeasuredDigit moved Reference (lift before) = lift (clearMeasuredDigit ports
      Reference before) := by
  intro moved lift
  let coordinates := referenceBankCoordinates ports.wires ports.qubits Reference
  let cleared := clearMeasuredDigit ports Reference before
  have aligned := coordinates.apply_symm_apply
    (Partner.zeroBits active, (coordinates before).2)
  have zero : (bankCoordinates ports.wires ports.qubits cleared.1).1 =
    Partner.zeroBits active := congrArg Prod.fst aligned
  have outside : (bankCoordinates ports.wires ports.qubits cleared.1).2 =
    (bankCoordinates ports.wires ports.qubits before.1).2 :=
    congrArg (fun entry => entry.2.1) aligned
  have reference : cleared.2 = before.2 := congrArg (fun entry => entry.2.2) aligned
  have transported := transported_window_clear ports transport same Reference before.1 cleared.1
    before.2 zero outside
  exact transported.trans (Prod.ext rfl reference.symm)

private lemma transported_measured_geometry {outer inner : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports outer total active)
    (transport : Transport outer inner) (same : outer.quantumLayout.wires =
      inner.quantumLayout.wires) (Reference : Register)
    (before terminal : (outer.register.prod Reference).Index) (digit : Bits active)
    (selected :
      let moved := actualWindowPortsTransport ports transport same
      let lift := basisOfEqualWires outer.quantumLayout inner.quantumLayout same
      (bankCoordinates moved.wires moved.qubits (lift before.1)).1 = digit)
    (cleared :
      let moved := actualWindowPortsTransport ports transport same
      let lift := (basisOfEqualWires outer.quantumLayout inner.quantumLayout same).prodCongr
        (Equiv.refl Reference.Index)
      clearMeasuredDigit moved Reference (lift before) = lift terminal) :
    (bankCoordinates ports.wires ports.qubits before.1).1 = digit ∧
      clearMeasuredDigit ports Reference before = terminal :=
  ⟨(transported_window_digit ports transport same before.1).symm.trans selected,
    ((basisOfEqualWires outer.quantumLayout inner.quantumLayout same).prodCongr
      (Equiv.refl Reference.Index)).injective
        ((transported_clear_commutes ports transport same Reference before).symm.trans cleared)⟩

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
