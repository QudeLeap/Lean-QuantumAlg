/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Reuse.WidthPlacement
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement.Carrier
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Reuse.Initial
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Reuse.Boundary

/-!
# Complete source projections for the placed reused EEA

The retained register reads still cover every physical position outside
the saved A word, including the six tails, Work2, lengths and internal flags.
The pool, reset numerator and C/N/W equalities concern the actual projected
source. The bitwise conditions imply these equalities by source_pool_eq,
source_numerator_eq and source_flags_eq. The same placement reads A in
intrinsic physical order and preserves the caller's entire complement.
-/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentReuse.WidthPlacement

noncomputable section

open QuantumAlg.EncodedBit
open ControlledResidentWidthPlacement

/-- Complete actual reset and retention suffice for the placed original reused forward. -/
lemma forward_saved_reset_of_source (modulus carrier : Nat) (within : modulus.size ≤ carrier)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation)
    (input : Fin (2 ^ modulus.size)) (coprime : Nat.Coprime input.val modulus)
    (positive : 0 < input.val) (bounded : input.val < modulus)
    (pool : Pool modulus.size) (addressZero : pool.1 = 0) (prefixZero : pool.2.1 = 0)
    (borrowZero : pool.2.2 = false) (flags : ControlledResidentFrame.Flags)
    (selected : flags.2.1 = true) (state : ControlledResidentFrame.Data carrier)
    (retained : ∀ bit : EncodedBit (SharedEEA.encoding modulus.size),
      modulus.size ≤ bit.wire.val →
        (carrierBit within (registerBit modulus.size bit)).get state =
          bit.get (ControlledResident.initial modulus input 0 pool flags).1.1.1)
    (poolSame : (source within state).1.1.2 = pool)
    (numeratorZero : (source within state).1.2 = 0)
    (flagsSame : (source within state).2 = flags) :
    (forward modulus carrier within nontrivial).applyNormalized environment (ket carrier state) =
      ket carrier (assemble within
        (ControlledResidentReuse.result modulus input positive bounded
          (savedPhysicalWord within state) pool flags) (complement within state)) := by
  apply apply_at_source within (ControlledResidentReuse.forward modulus nontrivial)
  exact ControlledResidentReuse.forward_saved_reset modulus nontrivial environment input coprime
    positive bounded pool addressZero prefixZero borrowZero flags selected (source within state)
    (fun bit outside => (source_read within (registerBit modulus.size bit) state).trans
      (retained bit outside))
    poolSame numeratorZero flagsSame

/-- The intrinsic same-forward dagger consumes actual post-reset history on those same wires. -/
lemma backward_saved_reset_of_source (modulus carrier : Nat) (within : modulus.size ≤ carrier)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation)
    (input : Fin (2 ^ modulus.size)) (coprime : Nat.Coprime input.val modulus)
    (positive : 0 < input.val) (bounded : input.val < modulus)
    (pool : Pool modulus.size) (addressZero : pool.1 = 0) (prefixZero : pool.2.1 = 0)
    (borrowZero : pool.2.2 = false) (flags : ControlledResidentFrame.Flags)
    (selected : flags.2.1 = true) (state : ControlledResidentFrame.Data carrier)
    (retained : ∀ bit : EncodedBit (SharedEEA.encoding modulus.size),
      modulus.size ≤ bit.wire.val →
        (carrierBit within (registerBit modulus.size bit)).get state =
          bit.get (ControlledResident.result modulus input positive bounded 0 pool flags).1.1.1)
    (poolSame : (source within state).1.1.2 = pool)
    (numeratorZero : (source within state).1.2 = 0)
    (flagsSame : (source within state).2 = flags) :
    (backward modulus carrier within nontrivial).applyNormalized environment (ket carrier state) =
      ket carrier (assemble within
        (ControlledResidentReuse.initial modulus input (savedPhysicalWord within state) pool flags)
        (complement within state)) := by
  apply apply_at_source within (ControlledResidentReuse.backward modulus nontrivial)
  exact ControlledResidentReuse.backward_saved_reset modulus nontrivial environment input coprime
    positive bounded pool addressZero prefixZero borrowZero flags selected (source within state)
    (fun bit outside => (source_read within (registerBit modulus.size bit) state).trans
      (retained bit outside))
    poolSame numeratorZero flagsSame

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentReuse.WidthPlacement
