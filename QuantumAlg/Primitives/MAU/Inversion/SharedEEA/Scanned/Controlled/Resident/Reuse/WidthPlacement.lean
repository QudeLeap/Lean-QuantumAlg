/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Reuse

/-!
# Place the actual intrinsic reused forward and its own intrinsic adjoint

The width-dependent A/Y exchange and complete Work2 reversal are already
inside the original intrinsic reused program. Only that complete body is
placed on the carrier. Carrier-width reuse is never applied around a
previously placed body. No equality between those distinct address maps is
assumed, and no extra SWAP or gate is executed by this coordinate map.

The backward below places the original intrinsic backward. An equality of
this syntax with a carrier-level dagger would require a separate structural
placement/dagger theorem; a matrix equality is not a native-list equality.
-/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentReuse.WidthPlacement

noncomputable section

open QuantumAlg.EncodedBit

open ControlledResidentWidthPlacement

def forward (modulus carrier : Nat) (within : modulus.size ≤ carrier)
    (nontrivial : 1 < modulus) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (ControlledResidentFrame.encoding carrier).width).toQuantum :=
  place within (ControlledResidentReuse.forward modulus nontrivial)

def backward (modulus carrier : Nat) (within : modulus.size ≤ carrier)
    (nontrivial : 1 < modulus) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (ControlledResidentFrame.encoding carrier).width).toQuantum :=
  place within (ControlledResidentReuse.backward modulus nontrivial)

/-- The same complete original reused forward executes before width placement. -/
lemma forward_initial (modulus carrier : Nat) (within : modulus.size ≤ carrier)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation)
    (input savedPhysicalWord : Fin (2 ^ modulus.size))
    (coprime : Nat.Coprime input.val modulus) (positive : 0 < input.val)
    (bounded : input.val < modulus) (pool : Pool modulus.size)
    (addressZero : pool.1 = 0) (prefixZero : pool.2.1 = 0) (borrowZero : pool.2.2 = false)
    (flags : ControlledResidentFrame.Flags) (selected : flags.2.1 = true)
    (saved : Complement within) :
    (forward modulus carrier within nontrivial).applyNormalized environment
        (ket carrier (assemble within
          (ControlledResidentReuse.initial modulus input savedPhysicalWord pool flags) saved)) =
      ket carrier (assemble within
        (ControlledResidentReuse.result modulus input positive bounded savedPhysicalWord pool flags)
        saved) :=
  apply_of_intrinsic within (ControlledResidentReuse.forward modulus nontrivial)
    environment _ _ saved
    (ControlledResidentReuse.forward_initial modulus nontrivial environment input savedPhysicalWord
      coprime positive bounded pool addressZero prefixZero borrowZero flags selected)

/-- The original intrinsic same-forward adjoint restores every intrinsic and complementary field. -/
lemma backward_result (modulus carrier : Nat) (within : modulus.size ≤ carrier)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation)
    (input savedPhysicalWord : Fin (2 ^ modulus.size))
    (coprime : Nat.Coprime input.val modulus) (positive : 0 < input.val)
    (bounded : input.val < modulus) (pool : Pool modulus.size)
    (addressZero : pool.1 = 0) (prefixZero : pool.2.1 = 0) (borrowZero : pool.2.2 = false)
    (flags : ControlledResidentFrame.Flags) (selected : flags.2.1 = true)
    (saved : Complement within) :
    (backward modulus carrier within nontrivial).applyNormalized environment
        (ket carrier (assemble within
          (ControlledResidentReuse.result modulus input positive bounded
            savedPhysicalWord pool flags) saved)) =
      ket carrier (assemble within
        (ControlledResidentReuse.initial modulus input savedPhysicalWord pool flags) saved) :=
  apply_of_intrinsic within (ControlledResidentReuse.backward modulus nontrivial)
    environment _ _ saved
    (ControlledResidentReuse.backward_result modulus nontrivial environment input savedPhysicalWord
      coprime positive bounded pool addressZero prefixZero borrowZero flags selected)

/-- Native events include the complete original initialization, correction and cleanup. -/
lemma forward_eventTrace (modulus carrier : Nat) (within : modulus.size ≤ carrier)
    (nontrivial : 1 < modulus) :
    (forward modulus carrier within nontrivial).eventTrace =
      (ControlledResidentReuse.forward modulus nontrivial).eventTrace :=
  place_eventTrace within (ControlledResidentReuse.forward modulus nontrivial)

lemma backward_eventTrace (modulus carrier : Nat) (within : modulus.size ≤ carrier)
    (nontrivial : 1 < modulus) :
    (backward modulus carrier within nontrivial).eventTrace =
      (ControlledResidentReuse.backward modulus nontrivial).eventTrace :=
  place_eventTrace within (ControlledResidentReuse.backward modulus nontrivial)

lemma forward_eventCost (modulus carrier : Nat) (within : modulus.size ≤ carrier)
    (nontrivial : 1 < modulus) :
    (forward modulus carrier within nontrivial).eventCost =
      (ControlledResidentReuse.forward modulus nontrivial).eventCost := by
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost, forward_eventTrace,
    UnitaryCircuit.ofList_eventTrace_eq_eventCost]

lemma backward_eventCost (modulus carrier : Nat) (within : modulus.size ≤ carrier)
    (nontrivial : 1 < modulus) :
    (backward modulus carrier within nontrivial).eventCost =
      (forward modulus carrier within nontrivial).eventCost := by
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost, backward_eventTrace,
    UnitaryCircuit.ofList_eventTrace_eq_eventCost,
    ControlledResidentReuse.backward_eventCost, forward_eventCost]

lemma forward_quantumTime (modulus carrier : Nat) (within : modulus.size ≤ carrier)
    (nontrivial : 1 < modulus) :
    (forward modulus carrier within nontrivial).evaluatedEventDepth Resource.Event.quantumDuration =
      (ControlledResidentReuse.forward modulus nontrivial).evaluatedEventDepth
        Resource.Event.quantumDuration :=
  place_quantumTime within (ControlledResidentReuse.forward modulus nontrivial)
    Resource.Event.quantumDuration

lemma backward_quantumTime (modulus carrier : Nat) (within : modulus.size ≤ carrier)
    (nontrivial : 1 < modulus) :
    (backward modulus carrier within nontrivial).evaluatedEventDepth
        Resource.Event.quantumDuration =
      (forward modulus carrier within nontrivial).evaluatedEventDepth
        Resource.Event.quantumDuration :=
  (place_quantumTime within (ControlledResidentReuse.backward modulus nontrivial)
    Resource.Event.quantumDuration).trans
    ((ControlledResidentReuse.backward_quantumTime modulus nontrivial).trans
      (forward_quantumTime modulus carrier within nontrivial).symm)

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentReuse.WidthPlacement
