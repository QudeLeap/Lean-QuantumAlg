/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Readout.Scope
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Column

/-! # The measured digit and the canonical successor survive the two actual lexical exits -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma basis_of_equal_wires_comp {a b c : Nat}
    (outer : QuantumLayout a) (middle : QuantumLayout b) (inner : QuantumLayout c)
    (first : outer.wires = middle.wires) (last : middle.wires = inner.wires)
    (basis : outer.Basis) :
    basisOfEqualWires middle inner last (basisOfEqualWires outer middle first basis) =
      basisOfEqualWires outer inner (first.trans last) basis := by
  let direct := positionsOfEqualWires outer inner (first.trans last)
  let outward := positionsOfEqualWires outer middle first
  let onward := positionsOfEqualWires middle inner last
  let entered := basisOfEqualWires outer middle first basis
  let twice := basisOfEqualWires middle inner last entered
  let once := basisOfEqualWires outer inner (first.trans last) basis
  funext selected
  apply Fin.ext
  let original := direct.symm selected
  have right : direct original = selected := direct.apply_symm_apply selected
  have left : onward (outward original) = selected := Fin.ext (congrArg Fin.val right)
  have movedFirst := basisOfEqualWires_value outer middle first basis original
  have movedLast := basisOfEqualWires_value middle inner last entered (outward original)
  have movedOnce := basisOfEqualWires_value outer inner (first.trans last) basis original
  exact (congrArg (fun wire => (twice wire).val) left.symm).trans
    (movedLast.trans (movedFirst.trans (movedOnce.symm.trans
      (congrArg (fun wire => (once wire).val) right))))

private lemma reference_transport_composes {A B C Ref : Type}
    (enter : A ≃ B) (exit : B ≃ C) (both : A ≃ C)
    (actual : ∀ basis, exit (enter basis) = both basis) (basis : A × Ref) :
    (exit.prodCongr (Equiv.refl Ref)) ((enter.prodCongr (Equiv.refl Ref)) basis) =
      (both.prodCongr (Equiv.refl Ref)) basis :=
  Prod.ext (actual basis.1) rfl

private def transportedPortsTwice
    {outer middle inner : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports outer total active)
    (first : Transport outer middle) (firstOrder : outer.quantumLayout.wires =
      middle.quantumLayout.wires)
    (last : Transport middle inner)
    (lastOrder : middle.quantumLayout.wires = inner.quantumLayout.wires) :
    Ports inner total active :=
  actualWindowPortsTransport (outer := middle) (inner := inner)
    (actualWindowPortsTransport (outer := outer) (inner := middle) ports first firstOrder)
    last lastOrder

private def scopeMeasurementBasis {outer inner : RuntimeCtx .quantum}
    (same : outer.quantumLayout.wires = inner.quantumLayout.wires) (Reference : Register) :
    (outer.register.prod Reference).Index ≃ (inner.register.prod Reference).Index :=
  (basisOfEqualWires outer.quantumLayout inner.quantumLayout same).prodCongr
    (Equiv.refl Reference.Index)

private lemma scope_measurement_basis_comp {outer middle inner : RuntimeCtx .quantum}
    (first : outer.quantumLayout.wires = middle.quantumLayout.wires)
    (last : middle.quantumLayout.wires = inner.quantumLayout.wires)
    (Reference : Register) (basis : (outer.register.prod Reference).Index) :
    scopeMeasurementBasis last Reference (scopeMeasurementBasis first Reference basis) =
      scopeMeasurementBasis (first.trans last) Reference basis :=
  reference_transport_composes (Ref := Reference.Index)
    (basisOfEqualWires outer.quantumLayout middle.quantumLayout first)
    (basisOfEqualWires middle.quantumLayout inner.quantumLayout last)
    (basisOfEqualWires outer.quantumLayout inner.quantumLayout (first.trans last))
    (basis_of_equal_wires_comp outer.quantumLayout middle.quantumLayout inner.quantumLayout
      first last) basis

private lemma two_measurement_scopes_keep_geometry
    {outer middle inner : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports outer total active)
    (first : Transport outer middle) (firstOrder : outer.quantumLayout.wires =
      middle.quantumLayout.wires)
    (last : Transport middle inner)
    (lastOrder : middle.quantumLayout.wires = inner.quantumLayout.wires)
    (Reference : Register) (before terminal : (outer.register.prod Reference).Index)
    (digit : Bits active)
    (observed :
      let copied := transportedPortsTwice ports first firstOrder last lastOrder
      let prepare := scopeMeasurementBasis firstOrder Reference
      let enter := scopeMeasurementBasis lastOrder Reference
      (bankCoordinates copied.wires copied.qubits (enter (prepare before)).1).1 = digit)
    (cleared :
      let copied := transportedPortsTwice ports first firstOrder last lastOrder
      let prepare := scopeMeasurementBasis firstOrder Reference
      let enter := scopeMeasurementBasis lastOrder Reference
      clearMeasuredDigit copied Reference (enter (prepare before)) = enter (prepare terminal)) :
    (bankCoordinates ports.wires ports.qubits before.1).1 = digit ∧
      clearMeasuredDigit ports Reference before = terminal := by
  let next := actualWindowPortsTransport (outer := outer) (inner := middle) ports first firstOrder
  let lift := scopeMeasurementBasis firstOrder Reference
  have released := transported_measured_geometry next last lastOrder Reference
    (lift before) (lift terminal) digit observed cleared
  exact transported_measured_geometry ports first firstOrder Reference before terminal digit
    released.1 released.2

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
