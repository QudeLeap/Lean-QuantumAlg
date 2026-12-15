/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Save
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Reset

/-!
# Saved normal output admits the actual reset and fresh reused backward

Every non-A source read comes from the genuine normal output. Saving an
arbitrary complete physical A retains those reads, the selected clean pool
and the actual normal selector. The existing full-capacity reset then clears
the same complete numerator, before the original independent reused backward
executes. Its resulting complement is the actual post-reset complement.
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

/-- The genuine normal output with the complete physical saved word written into A. -/
def savedNormal (value : Fin (2 ^ capacity)) : Frame.Raw capacity :=
  withSavedWord value (Normal.Readout.output modulus capacity within
    input numerator flags positive bounded)

/-- Saving preserves the complete actual original normal-result history outside A. -/
lemma savedNormal_register (value : Fin (2 ^ capacity))
    (bit : EncodedBit (SharedEEA.encoding modulus.size)) (outside : modulus.size ≤ bit.wire.val) :
    (carrierBit within (ControlledResidentReuse.WidthPlacement.registerBit modulus.size bit)).get
        (savedNormal modulus capacity within input numerator flags positive bounded value) =
      bit.get (ControlledResident.result modulus (Frame.Field.lowWord modulus.size input)
        positive bounded 0 (0, (0, false)) flags).1.1.1 := by
  have source := Normal.Readout.output_source modulus capacity within
    input numerator flags positive bounded
  have actual := congrArg (fun point : Frame.Raw modulus.size => bit.get point.1.1.1) source
  have cleared :
      (ControlledResident.result modulus (Frame.Field.lowWord modulus.size input)
        positive bounded (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags).1.1.1 =
      (ControlledResident.result modulus (Frame.Field.lowWord modulus.size input)
        positive bounded 0 (0, (0, false)) flags).1.1.1 := rfl
  exact (withSavedWord_register_other within value _ bit outside).trans
    ((source_read within (ControlledResidentReuse.WidthPlacement.registerBit modulus.size bit)
      _).symm.trans (actual.trans (congrArg bit.get cleared)))

/-- The entire genuine selected normal-output pool survives the saved-word update. -/
lemma savedNormal_clean (value : Fin (2 ^ capacity)) :
    SelectedCleanPool within
      (savedNormal modulus capacity within input numerator flags positive bounded value) :=
  withSavedWord_clean within value _ (Normal.Readout.output_selectedCleanPool
    modulus capacity within input numerator flags positive bounded)

/-- All three genuine independent normal-output controls survive saving. -/
lemma savedNormal_flags (value : Fin (2 ^ capacity)) :
    (savedNormal modulus capacity within input numerator flags positive bounded value).2 = flags :=
  (withSavedWord_flags value _).trans
    (Normal.Readout.output_flags modulus capacity within input numerator flags positive bounded)

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (sameWires : (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (output : Fin capacity → CWriteRef ctx (.finite 2))
  (outputDistinct : Function.Injective fun index => (output index).key)
  (mask : CWriteRef ctx (.bits capacity))

include outputDistinct in
/-- The actual full reset and genuine fresh backward consume the retained normal history. -/
lemma savedNormal_reset_backward (value : Fin (2 ^ capacity)) (nontrivial : 1 < modulus)
    (coprime : Nat.Coprime (Frame.Field.lowWord modulus.size input).val modulus)
    (selected : flags.2.1 = true) (environment : OracleModel.empty.Interpretation)
    (store : Execution.Store ctx) :
    let state := savedNormal modulus capacity within input numerator flags positive bounded value
    (Reuse.backward modulus capacity within nontrivial).applyNormalized environment
        (ket capacity (resetState (services := services) sameWires output mask store state)) =
      ket capacity (assemble within
        (ControlledResidentReuse.initial modulus (Frame.Field.lowWord modulus.size input)
          (Readout.savedA within state) (0, (0, false)) state.2)
        (complement within (resetState
          (services := services) sameWires output mask store state))) := by
  dsimp only
  apply reusedBackward_after_reset (services := services) sameWires output outputDistinct mask
    modulus within nontrivial environment (Frame.Field.lowWord modulus.size input)
    coprime positive bounded store
  · exact savedNormal_clean modulus capacity within input numerator flags positive bounded value
  · exact (congrArg (fun controls : Frame.Controls => controls.2.1)
      (savedNormal_flags modulus capacity within
        input numerator flags positive bounded value)).trans
        selected
  · intro bit outside
    have actual := savedNormal_register modulus capacity within
      input numerator flags positive bounded value bit outside
    have same := savedNormal_flags modulus capacity within input numerator flags
      positive bounded value
    rw [same]
    exact actual

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call
