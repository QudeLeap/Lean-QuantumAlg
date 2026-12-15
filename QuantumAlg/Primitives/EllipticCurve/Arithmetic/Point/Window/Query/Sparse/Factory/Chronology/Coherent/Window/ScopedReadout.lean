/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Readout.Scopes
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.ScopedBasisEquiv

/-! # The actual measured successor is read on the original outer quantum wires -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma scope_basis_from_inner {R S : Register} (same : R = S) (basis : S.Index) :
    cast (congrArg Register.Index same) (cast (congrArg Register.Index same.symm) basis) =
      basis := by
  cases same
  rfl

private lemma enter_readout_scopes
    {outer middle inner : RuntimeCtx .quantum}
    (firstOrder : outer.quantumLayout.wires = middle.quantumLayout.wires)
    (lastOrder : middle.quantumLayout.wires = inner.quantumLayout.wires)
    (Reference : Register)
    (scope : outer.register.prod Reference = inner.register.prod Reference)
    (castExact : ∀ original : (outer.register.prod Reference).Index,
      cast (congrArg Register.Index scope) original =
        scopeMeasurementBasis (firstOrder.trans lastOrder) Reference original)
    (basis : (outer.register.prod Reference).Index) :
    scopeMeasurementBasis lastOrder Reference (scopeMeasurementBasis firstOrder Reference basis) =
      cast (congrArg Register.Index scope) basis :=
  (scope_measurement_basis_comp firstOrder lastOrder Reference basis).trans (castExact basis).symm

private lemma change_scoped_readout {A B Digit : Type} (move : A → B) (select : B → Digit)
    (clear : B → B) (before terminal : A) (after goal : B) (digit : Digit)
    (first : move before = after) (last : move terminal = goal)
    (observed : select after = digit) (cleared : clear after = goal) :
    select (move before) = digit ∧ clear (move before) = move terminal :=
  ⟨(congrArg select first).trans observed,
    (congrArg clear first).trans (cleared.trans last.symm)⟩

private def readout_geometry_across_scope_cast
    {outer middle inner : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports outer total active)
    (first : Transport outer middle) (firstOrder : outer.quantumLayout.wires =
      middle.quantumLayout.wires)
    (last : Transport middle inner)
    (lastOrder : middle.quantumLayout.wires = inner.quantumLayout.wires)
    (Reference : Register)
    (scope : outer.register.prod Reference = inner.register.prod Reference)
    (castExact : ∀ original : (outer.register.prod Reference).Index,
      cast (congrArg Register.Index scope) original =
        scopeMeasurementBasis (firstOrder.trans lastOrder) Reference original)
    (after : (inner.register.prod Reference).Index)
    (target : (outer.register.prod Reference).Index) (digit : Bits active) :=
  let successor := cast (congrArg Register.Index scope.symm) after
  let lift := scopeMeasurementBasis firstOrder Reference
  let enter := scopeMeasurementBasis lastOrder Reference
  let rebuild := enter_readout_scopes firstOrder lastOrder Reference scope castExact
  let reached := (rebuild successor).trans (scope_basis_from_inner scope after)
  let ended := rebuild target
  let copied := transportedPortsTwice ports first firstOrder last lastOrder
  let read (value : (inner.register.prod Reference).Index) :=
    (bankCoordinates copied.wires copied.qubits value.1).1
  let accept := change_scoped_readout (enter ∘ lift) read (clearMeasuredDigit copied Reference)
    successor target after _ digit reached ended
  let carry := two_measurement_scopes_keep_geometry ports first firstOrder last lastOrder
    Reference successor target digit
  fun observed cleared =>
    let actual := accept observed cleared
    PLift.up (carry actual.1 actual.2)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
