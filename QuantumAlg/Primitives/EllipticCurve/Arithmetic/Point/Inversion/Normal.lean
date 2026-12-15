/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Boundary
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Normal
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement.Identity

/-!
# The original normal-controlled forward on the actual parameterized point frame

The intrinsic normal-controlled body is completed before width placement.
Its active boundary is established from every named physical source field;
its inactive law permits arbitrary internal history, numerator, C/W and
unused capacity systems under precisely the original clean-pool/control promises.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal

noncomputable section

open MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

/-- Place the same original normal-controlled forward beside the complete existing complement. -/
def program (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum :=
  place within (ControlledResidentNormal.program modulus nontrivial)

lemma program_initial_active (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation)
    (input numerator : Fin (2 ^ modulus.size)) (coprime : Nat.Coprime input.val modulus)
    (positive : 0 < input.val) (bounded : input.val < modulus)
    (pool : Pool modulus.size) (addressZero : pool.1 = 0) (prefixZero : pool.2.1 = 0)
    (borrowZero : pool.2.2 = false) (flags : ControlledResidentFrame.Flags)
    (selected : flags.2.1 = true) (state : Frame.Raw capacity)
    (reads : SourceReads within state
      (ControlledResident.initial modulus input numerator pool flags)) :
    (program modulus capacity within nontrivial).applyNormalized environment (ket capacity state) =
      ket capacity (assemble within
        (ControlledResident.result modulus input positive bounded numerator pool flags)
        (complement within state)) := by
  apply apply_at_source within (ControlledResidentNormal.program modulus nontrivial)
  have same : source within state =
      ControlledResident.initial modulus input numerator pool flags :=
    source_eq_of_actual_fields within state _ reads
  rw [same]
  exact ControlledResidentNormal.program_initial_active modulus nontrivial environment
    input numerator coprime positive bounded pool addressZero prefixZero borrowZero flags selected

/-- All original inactive inputs survive, without global padding or payload high-zero promises. -/
lemma program_apply_disabled (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation)
    (state : Frame.Raw capacity) (clean : SelectedCleanPool within state)
    (control : state.1.1.1.control = false)
    (disabled : (Frame.normalBit capacity).get state = false) :
    (program modulus capacity within nontrivial).applyNormalized environment (ket capacity state) =
      ket capacity state := by
  have pool := selectedCleanPool_source within state clean
  have internal := (Readout.controlBit_source_get within state).trans control
  have normal := (Readout.N_actual within state).trans disabled
  have actual := ControlledResidentNormal.program_apply_disabled modulus nontrivial environment
    (Readout.source within state) (congrArg (fun value => value.2.1) pool)
    (congrArg Prod.fst pool) (congrArg (fun value => value.2.2) pool) internal normal
  have placed := apply_at_source within (ControlledResidentNormal.program modulus nontrivial)
    environment state (Readout.source within state) actual
  have assembled : assemble within (Readout.source within state) (complement within state) =
      state := assemble_source_complement within state
  exact placed.trans (congrArg (ket capacity) assembled)


/-- Equal-capacity specialization preserves every original ordered native instruction. -/
lemma program_nativeWord_full (modulus : Nat) (nontrivial : 1 < modulus) :
    (program modulus modulus.size le_rfl nontrivial).nativeWord =
      (ControlledResidentNormal.program modulus nontrivial).nativeWord :=
  place_nativeWord_refl _ _

lemma program_eventTrace (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) :
    (program modulus capacity within nontrivial).eventTrace =
      (ControlledResidentNormal.program modulus nontrivial).eventTrace :=
  place_eventTrace within _

lemma program_quantumTime (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) :
    (program modulus capacity within nontrivial).evaluatedEventDepth
        Resource.Event.quantumDuration =
      (ControlledResidentNormal.program modulus nontrivial).evaluatedEventDepth
        Resource.Event.quantumDuration :=
  place_quantumTime within _ _

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal
