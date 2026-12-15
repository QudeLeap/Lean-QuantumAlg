/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Save.Normal

/-!
# Fresh reused backward on the full reset label derived by runtime reset

The complete numerator is zero while the actual saved A and original normal
history remain. The genuine independent backward returns its initial source
beside precisely this reset label's complement. This point law is consumed
after the actual runtime reset and control preparation identify that label.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call

noncomputable section

open QuantumAlg EncodedBit
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

variable (modulus capacity : Nat) (within : modulus.size ≤ capacity)
  (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
  (positive : 0 < (Frame.Field.lowWord modulus.size input).val)
  (bounded : (Frame.Field.lowWord modulus.size input).val < modulus)
  (value : Fin (2 ^ capacity))

/-- The actual normal history with its saved A and complete physical numerator reset. -/
def clearedNormal : Frame.Raw capacity :=
  withNumerator (savedNormal modulus capacity within
    input numerator flags positive bounded value) 0

/-- Fresh reused backward's complete output includes the reset label's actual complement. -/
def recoveredNormal : Frame.Raw capacity :=
  let state := clearedNormal modulus capacity within input numerator flags positive bounded value
  assemble within
    (ControlledResidentReuse.initial modulus (Frame.Field.lowWord modulus.size input)
      (Readout.savedA within state) (0, (0, false)) state.2) (complement within state)

/-- Actual full-Y reset discharges the original fresh backward's entire source contract. -/
lemma clearedNormal_backward (nontrivial : 1 < modulus)
    (coprime : Nat.Coprime (Frame.Field.lowWord modulus.size input).val modulus)
    (selected : flags.2.1 = true) (environment : OracleModel.empty.Interpretation) :
    (Reuse.backward modulus capacity within nontrivial).applyNormalized environment
        (ket capacity (clearedNormal modulus capacity within
          input numerator flags positive bounded value)) =
      ket capacity (recoveredNormal modulus capacity within
        input numerator flags positive bounded value) := by
  apply Reuse.backward_saved_reset modulus capacity within nontrivial environment
    (Frame.Field.lowWord modulus.size input) coprime positive bounded
  · exact selectedCleanPool_withNumerator within _ 0
      (savedNormal_clean modulus capacity within input numerator flags positive bounded value)
  · exact (congrArg (fun controls : Frame.Controls => controls.2.1)
      (savedNormal_flags modulus capacity within
        input numerator flags positive bounded value)).trans selected
  · intro bit outside
    have actual := savedNormal_register modulus capacity within
      input numerator flags positive bounded value bit outside
    have same := savedNormal_flags modulus capacity within input numerator flags
      positive bounded value
    change _ = bit.get (ControlledResident.result modulus
      (Frame.Field.lowWord modulus.size input) positive bounded 0 (0, (0, false))
      (savedNormal modulus capacity within input numerator flags positive bounded value).2).1.1.1
    rw [same]
    exact (register_withNumerator within _ 0 bit).trans actual
  · intro index
    rw [Frame.numeratorBit_get]
    exact Nat.zero_testBit index.val

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call
