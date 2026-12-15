/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier

/-! # One exact retained inverse row clears its physical digit and preserves the rest -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private abbrev clearMeasuredDigit {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports ctx totalBits active) (Reference : Register)
    (basis : (ctx.register.prod Reference).Index) :=
  let coordinates := referenceBankCoordinates ports.wires ports.qubits Reference
  coordinates.symm (Partner.zeroBits active, (coordinates basis).2)

private lemma measured_inverse_column {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports ctx totalBits active) (Reference : Register) (before : Store ctx)
    (outcome : Bits active) (basis : (ctx.register.prod Reference).Index) :
    let digit := (bankCoordinates ports.wires ports.qubits basis.1).1
    let scalar := measuredWindowScalar ports before outcome digit
    (sourceWindowKraus ports Reference before outcome).applyVec
        (NormalizedVector.ket basis : HilbertVector (ctx.register.prod Reference)) =
      scalar • (NormalizedVector.ket (clearMeasuredDigit ports Reference basis) :
        HilbertVector (ctx.register.prod Reference)) := by
  intro digit scalar
  let coordinates := referenceBankCoordinates ports.wires ports.qubits Reference
  let target := clearMeasuredDigit ports Reference basis
  have targetCoordinates : coordinates target = (Partner.zeroBits active, (coordinates basis).2) :=
    coordinates.apply_symm_apply _
  ext row
  rw [HilbertOperator.applyVec_ket, Feedback.window_source_suffix_entry]
  have same : ((coordinates row).1 = Partner.zeroBits active ∧
      (coordinates row).2 = (coordinates basis).2) ↔ row = target := by
    constructor
    · intro observed
      have measured : coordinates row = (Partner.zeroBits active, (coordinates basis).2) :=
        Prod.ext observed.1 observed.2
      exact coordinates.injective (measured.trans targetCoordinates.symm)
    · intro observed
      subst row
      exact ⟨(congrArg Prod.fst targetCoordinates : (coordinates target).1 = _),
        (congrArg Prod.snd targetCoordinates : (coordinates target).2 = _)⟩
  have input : (coordinates basis).1 = digit := rfl
  change (if (coordinates row).1 = Partner.zeroBits active ∧
      (coordinates row).2 = (coordinates basis).2 then
        Partner.fourierRows true active outcome (coordinates basis).1 *
          Partner.phaseBasis active
            (Partner.suffixPhases true ports.start active (fun _ => 1)
              (Feedback.storedPrefix ports before)) digit
      else 0) = _
  by_cases measured : row = target
  · rw [ite_eq_left (same.mpr measured), input]
    change scalar = scalar * NormalizedVector.ket target row
    rw [NormalizedVector.ket_apply, ite_eq_left measured, mul_one]
  · rw [ite_eq_right (fun observed => measured (same.mp observed))]
    change 0 = scalar * NormalizedVector.ket target row
    rw [NormalizedVector.ket_apply, ite_eq_right measured, mul_zero]

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
