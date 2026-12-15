/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Reuse.WidthPlacement
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Reuse.Inactive

/-!
# Inactive original reused inversion with an arbitrary carrier complement

The unchanged original inactive domain admits arbitrary payload and history
values. Only its original three clean pool fields, internal selector and
normal selector are assumed. The complete physical complement stays arbitrary.
-/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentReuse.WidthPlacement

noncomputable section

open ControlledResidentWidthPlacement

/-- An inactive original reused forward fixes the entire actual carrier label. -/
lemma forward_apply_disabled (modulus carrier : Nat) (within : modulus.size ≤ carrier)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation)
    (state : ControlledResidentFrame.Data carrier)
    (prefixZero : (source within state).1.1.2.2.1 = 0)
    (addressZero : (source within state).1.1.2.1 = 0)
    (borrowZero : (source within state).1.1.2.2.2 = false)
    (control : (source within state).1.1.1.control = false)
    (disabled : (source within state).2.2.1 = false) :
    (forward modulus carrier within nontrivial).applyNormalized environment (ket carrier state) =
      ket carrier state := by
  have actual := apply_at_source within (ControlledResidentReuse.forward modulus nontrivial)
    environment state (source within state)
    (ControlledResidentReuse.forward_apply_disabled modulus nontrivial environment
      (source within state) prefixZero addressZero borrowZero control disabled)
  rw [assemble_source_complement] at actual
  exact actual

/-- The original backward fixes the same complete inactive domain and arbitrary complement. -/
lemma backward_apply_disabled (modulus carrier : Nat) (within : modulus.size ≤ carrier)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation)
    (state : ControlledResidentFrame.Data carrier)
    (prefixZero : (source within state).1.1.2.2.1 = 0)
    (addressZero : (source within state).1.1.2.1 = 0)
    (borrowZero : (source within state).1.1.2.2.2 = false)
    (control : (source within state).1.1.1.control = false)
    (disabled : (source within state).2.2.1 = false) :
    (backward modulus carrier within nontrivial).applyNormalized environment (ket carrier state) =
      ket carrier state := by
  have actual := apply_at_source within (ControlledResidentReuse.backward modulus nontrivial)
    environment state (source within state)
    (ControlledResidentReuse.backward_apply_disabled modulus nontrivial environment
      (source within state) prefixZero addressZero borrowZero control disabled)
  rw [assemble_source_complement] at actual
  exact actual

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentReuse.WidthPlacement
