/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Save
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Reset
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Save.Restored
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Reuse.Adjoint
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded.Input

/-!
# Saved original history supplies the actual reset and reused forward

The multiplication save writes the complete physical A beside the original
seeded EEA history. The actual full-Y reset supplies zero on every original
numerator position before the genuine reused forward executes. The returned
label retains precisely that reset label's complement, with no clean-history
or loaded-value certificate requested from an enclosing point consumer.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call

noncomputable section

open QuantumAlg EncodedBit
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

variable (modulus capacity : Nat) (within : modulus.size ≤ capacity)
  (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)

/-- The same complete initial point label with its original saved A physically updated. -/
def savedInitial (value : Fin (2 ^ capacity)) : Frame.Raw capacity :=
  withSavedWord value (Normal.Readout.seeded modulus capacity within input numerator flags)

/-- All real original EEA registers outside A retain their complete initial values. -/
lemma savedInitial_register (value : Fin (2 ^ capacity))
    (bit : EncodedBit (SharedEEA.encoding modulus.size)) (outside : modulus.size ≤ bit.wire.val) :
    (carrierBit within (ControlledResidentReuse.WidthPlacement.registerBit modulus.size bit)).get
        (savedInitial modulus capacity within input numerator flags value) =
      bit.get (ControlledResident.initial modulus (Frame.Field.lowWord modulus.size input)
        0 (0, (0, false)) flags).1.1.1 :=
  (withSavedWord_register_other within value _ bit outside).trans
    (Normal.Readout.seeded_register modulus capacity within input numerator flags bit)

/-- The actual seeded selected pool remains clean after the original complete save. -/
lemma savedInitial_clean (value : Fin (2 ^ capacity)) :
    SelectedCleanPool within (savedInitial modulus capacity within input numerator flags value) :=
  withSavedWord_clean within value _
    (Normal.Readout.seeded_selectedCleanPool modulus capacity within input numerator flags)

/-- Saving changes none of the original C/N/W systems. -/
lemma savedInitial_flags (value : Fin (2 ^ capacity)) :
    (savedInitial modulus capacity within input numerator flags value).2 = flags :=
  (withSavedWord_flags value _).trans
    (Normal.Readout.seeded_flags modulus capacity within input numerator flags)

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (sameWires : (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (output : Fin capacity → CWriteRef ctx (.finite 2))
  (outputDistinct : Function.Injective fun index => (output index).key)
  (mask : CWriteRef ctx (.bits capacity))

include outputDistinct in
/-- The original full reset and reused forward consume the actual same saved initial history. -/
lemma savedInitial_reset_forward (value : Fin (2 ^ capacity)) (nontrivial : 1 < modulus)
    (coprime : Nat.Coprime (Frame.Field.lowWord modulus.size input).val modulus)
    (positive : 0 < (Frame.Field.lowWord modulus.size input).val)
    (bounded : (Frame.Field.lowWord modulus.size input).val < modulus)
    (selected : flags.2.1 = true) (environment : OracleModel.empty.Interpretation)
    (store : Execution.Store ctx) :
    let state := savedInitial modulus capacity within input numerator flags value
    (Reuse.forward modulus capacity within nontrivial).applyNormalized environment
        (ket capacity (resetState (services := services) sameWires output mask store state)) =
      ket capacity (assemble within
        (ControlledResidentReuse.result modulus (Frame.Field.lowWord modulus.size input)
          positive bounded (Readout.savedA within state) (0, (0, false)) state.2)
        (complement within
          (resetState (services := services) sameWires output mask store state))) := by
  dsimp only
  apply reusedForward_after_reset (services := services) sameWires output outputDistinct mask
    modulus within nontrivial environment (Frame.Field.lowWord modulus.size input)
    coprime positive bounded store
  · exact savedInitial_clean modulus capacity within input numerator flags value
  · exact (congrArg (fun controls : Frame.Controls => controls.2.1)
      (savedInitial_flags modulus capacity within input numerator flags value)).trans selected
  · intro bit outside
    have actual := savedInitial_register modulus capacity within
      input numerator flags value bit outside
    have same := savedInitial_flags modulus capacity within input numerator flags value
    rw [same]
    exact actual

/-- The genuine forward reaches the same cleared normal label from the proved initial image. -/
lemma savedInitial_cleared_forward (value : Fin (2 ^ capacity)) (nontrivial : 1 < modulus)
    (coprime : Nat.Coprime (Frame.Field.lowWord modulus.size input).val modulus)
    (positive : 0 < (Frame.Field.lowWord modulus.size input).val)
    (bounded : (Frame.Field.lowWord modulus.size input).val < modulus)
    (selected : flags.2.1 = true) (environment : OracleModel.empty.Interpretation) :
    (Reuse.forward modulus capacity within nontrivial).applyNormalized environment
        (ket capacity (withNumerator
          (savedInitial modulus capacity within input numerator flags value) 0)) =
      ket capacity (clearedNormal modulus capacity within
        input numerator flags positive bounded value) := by
  have backward := clearedNormal_backward modulus capacity within
    input numerator flags positive bounded value nontrivial coprime selected environment
  have inverse : (Reuse.forward modulus capacity within nontrivial).matrix environment =
      ((Reuse.backward modulus capacity within nontrivial).matrix environment)⁻¹ := by
    rw [Reuse.reused_backward_matrix_adjoint, Unitary.star_eq_inv, inv_inv]
  have transported := congrArg
    (fun state => (Reuse.forward modulus capacity within nontrivial).applyNormalized
      environment state) backward
  have restored := UnitaryCircuit.Realizes.dagger_applyNormalized_applyNormalized
    (Reuse.backward modulus capacity within nontrivial)
    (Reuse.forward modulus capacity within nontrivial) inverse
    (ket capacity (clearedNormal modulus capacity within
      input numerator flags positive bounded value))
  have actual := transported.symm.trans restored
  rw [recoveredNormal_restoredSeed] at actual
  exact actual

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call
