/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Boundary
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Reuse.WidthPlacement.Boundary
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Reuse.WidthPlacement.Inactive
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Reuse.WidthPlacement.NativeWord

/-!
# Original reused cleanup from actual point-frame reset and retained history

Saved A is arbitrary and read in its original intrinsic physical order.
Every selected non-A source bit is retained, including all six tail bits,
full Work2, four length words and five source flags. Only the selected Y
and scan-pool positions are zero; every unused capacity system is free.
The cleanup is the literal original reused backward, completed intrinsically
before width placement. It is not the adjoint of a carrier-width reversal.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Reuse

noncomputable section

open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

/-- The existing original reused backward on precisely the selected physical source systems. -/
def backward (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum :=
  ControlledResidentReuse.WidthPlacement.backward modulus capacity within nontrivial

/-- Complete actual retained history and physical Y reset admit every original saved-A value. -/
lemma backward_saved_reset (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation)
    (input : Fin (2 ^ modulus.size)) (coprime : Nat.Coprime input.val modulus)
    (positive : 0 < input.val) (bounded : input.val < modulus) (state : Frame.Raw capacity)
    (clean : SelectedCleanPool within state)
    (selected : (Frame.normalBit capacity).get state = true)
    (retained : ∀ bit : EncodedBit (SharedEEA.encoding modulus.size),
      modulus.size ≤ bit.wire.val →
        (carrierBit within (ControlledResidentReuse.WidthPlacement.registerBit
          modulus.size bit)).get state =
            bit.get (ControlledResident.result modulus input positive bounded
              0 (0, (0, false)) state.2).1.1.1)
    (reset : ∀ index : Fin modulus.size,
      (Frame.numeratorBit capacity ⟨index.val, by have bound := index.isLt; omega⟩).get state =
        false) :
    (backward modulus capacity within nontrivial).applyNormalized environment (ket capacity state) =
      ket capacity (assemble within
        (ControlledResidentReuse.initial modulus input (Readout.savedA within state)
          (0, (0, false)) state.2) (complement within state)) := by
  exact ControlledResidentReuse.WidthPlacement.backward_saved_reset_of_source modulus capacity
    within nontrivial environment input coprime positive bounded (0, (0, false)) rfl rfl rfl
    state.2 selected state retained
    (selectedCleanPool_source within state clean) (numerator_reset within state reset)
    (Readout.flags_actual within state)

/-- The original inactive cleanup fixes all caller bits, including every dirty complement bit. -/
lemma backward_apply_disabled (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation)
    (state : Frame.Raw capacity) (clean : SelectedCleanPool within state)
    (control : state.1.1.1.control = false)
    (disabled : (Frame.normalBit capacity).get state = false) :
    (backward modulus capacity within nontrivial).applyNormalized environment (ket capacity state) =
      ket capacity state := by
  have pool := selectedCleanPool_source within state clean
  exact ControlledResidentReuse.WidthPlacement.backward_apply_disabled modulus capacity within
    nontrivial environment state (congrArg (fun value => value.2.1) pool)
    (congrArg Prod.fst pool) (congrArg (fun value => value.2.2) pool)
    ((Readout.controlBit_source_get within state).trans control)
    ((Readout.N_actual within state).trans disabled)

/-- Equal-capacity cleanup keeps the original backward's complete native instruction word. -/
lemma backward_nativeWord_full (modulus : Nat) (nontrivial : 1 < modulus) :
    (backward modulus modulus.size le_rfl nontrivial).nativeWord =
      (ControlledResidentReuse.backward modulus nontrivial).nativeWord :=
  ControlledResidentReuse.WidthPlacement.backward_nativeWord_refl modulus nontrivial

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Reuse
