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
# The original reused forward after actual product saving and numerator reset

Multiplication consumes this original A/Y-reused forward, not the normal
forward used by the first division stage. The complete intrinsic reuse is
finished before capacity placement. Actual reset covers every selected
modulus.size numerator position, including the real extra high position
when a runtime modulus needs one more bit than its field-value width.
No global high-zero invariant is imposed on internal payload or history.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Reuse

noncomputable section

open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

/-- Place the literal original reused forward beside the entire existing caller complement. -/
def forward (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum :=
  ControlledResidentReuse.WidthPlacement.forward modulus capacity within nontrivial

/-- Actual reset and original initial history admit every saved physical A value. -/
lemma forward_saved_reset (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation)
    (input : Fin (2 ^ modulus.size)) (coprime : Nat.Coprime input.val modulus)
    (positive : 0 < input.val) (bounded : input.val < modulus) (state : Frame.Raw capacity)
    (clean : SelectedCleanPool within state)
    (selected : (Frame.normalBit capacity).get state = true)
    (retained : ∀ bit : EncodedBit (SharedEEA.encoding modulus.size),
      modulus.size ≤ bit.wire.val →
        (carrierBit within (ControlledResidentReuse.WidthPlacement.registerBit
          modulus.size bit)).get state =
            bit.get (ControlledResident.initial modulus input 0 (0, (0, false)) state.2).1.1.1)
    (reset : ∀ index : Fin modulus.size,
      (Frame.numeratorBit capacity ⟨index.val, by have bound := index.isLt; omega⟩).get state =
        false) :
    (forward modulus capacity within nontrivial).applyNormalized environment (ket capacity state) =
      ket capacity (assemble within
        (ControlledResidentReuse.result modulus input positive bounded (Readout.savedA within state)
          (0, (0, false)) state.2) (complement within state)) := by
  exact ControlledResidentReuse.WidthPlacement.forward_saved_reset_of_source modulus capacity
    within nontrivial environment input coprime positive bounded (0, (0, false)) rfl rfl rfl
    state.2 selected state retained
    (selectedCleanPool_source within state clean) (numerator_reset within state reset)
    (Readout.flags_actual within state)

/-- The same original inactive domain retains arbitrary source/history and all dirty complements. -/
lemma forward_apply_disabled (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation)
    (state : Frame.Raw capacity) (clean : SelectedCleanPool within state)
    (control : state.1.1.1.control = false)
    (disabled : (Frame.normalBit capacity).get state = false) :
    (forward modulus capacity within nontrivial).applyNormalized environment (ket capacity state) =
      ket capacity state := by
  have pool := selectedCleanPool_source within state clean
  exact ControlledResidentReuse.WidthPlacement.forward_apply_disabled modulus capacity within
    nontrivial environment state (congrArg (fun value => value.2.1) pool)
    (congrArg Prod.fst pool) (congrArg (fun value => value.2.2) pool)
    ((Readout.controlBit_source_get within state).trans control)
    ((Readout.N_actual within state).trans disabled)

/-- Full-capacity specialization retains the original forward's complete ordered native word. -/
lemma forward_nativeWord_full (modulus : Nat) (nontrivial : 1 < modulus) :
    (forward modulus modulus.size le_rfl nontrivial).nativeWord =
      (ControlledResidentReuse.forward modulus nontrivial).nativeWord :=
  ControlledResidentReuse.WidthPlacement.forward_nativeWord_refl modulus nontrivial

lemma forward_eventTrace (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) :
    (forward modulus capacity within nontrivial).eventTrace =
      (ControlledResidentReuse.forward modulus nontrivial).eventTrace :=
  place_eventTrace within _

lemma forward_quantumTime (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) :
    (forward modulus capacity within nontrivial).evaluatedEventDepth
        Resource.Event.quantumDuration =
      (ControlledResidentReuse.forward modulus nontrivial).evaluatedEventDepth
        Resource.Event.quantumDuration :=
  place_quantumTime within _ _

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Reuse
