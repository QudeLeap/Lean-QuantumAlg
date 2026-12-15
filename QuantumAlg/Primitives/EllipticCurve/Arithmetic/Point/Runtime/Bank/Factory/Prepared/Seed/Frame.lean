/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Load.Frame
import all QuantumAlg.Components.Classical.EllipticCurve.Input.References
import all QuantumAlg.Components.Gates.ClassicalMask.Bank.Embedding
import all QuantumAlg.Components.Encoded.Circuit.Placement.Suffix

/-!
# Resident seed and stored-modulus references after the same preparation

The original modulus, sampled coordinates and retained tables share the same
returned context. The seed targets the already allocated Window. One fresh
classical bit supplies the actual modulus load/body/unload lifetime.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Seed

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve

variable (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
  (empty : base.quantumWires = [])

/-- The same original modulus is read under the returned classical and quantum entries. -/
def modulusRead (input : CInputRef base (Input.shape w capacity)) :
    CInputRef (context base w capacity baseCount empty) (.unsignedWord (w + 1)) :=
  originalInput base w capacity baseCount empty (Input.modulusRef input)

/-- The seed acts on the physical suffix reserved by the original Window allocation. -/
lemma window_wires :
    (Initialization.windowLayout w).toQuantum.wires =
      (Load.windowBank base w capacity baseCount empty).layout.wires := rfl

/-- The lexical scratch key is chosen structurally before any stored input is read. -/
abbrev scratchKey : StorageKey :=
  (context base w capacity baseCount empty).canonicalFreshKey

/-- The actual modulus body retains every prepared quantum system and adds one classical bit. -/
abbrev scratchCtx := (context base w capacity baseCount empty).addWorkspace
  (scratchKey base w capacity baseCount empty) .bit
  (context base w capacity baseCount empty).canonicalFreshKey_fresh

/-- The complete physical register is unchanged by this actual classical scope entry. -/
lemma scratch_wires :
    (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wires =
      (scratchCtx base w capacity baseCount empty).quantumLayout.wires :=
  complete_wires base w capacity baseCount empty

/-- Every original input reference has its ordinary structural lift inside the scratch scope. -/
def scratchInput {shape : CShape}
    (input : CInputRef (context base w capacity baseCount empty) shape) :
    CInputRef (scratchCtx base w capacity baseCount empty) shape :=
  input.underWorkspace (scratchKey base w capacity baseCount empty) .bit
    (context base w capacity baseCount empty).canonicalFreshKey_fresh

/-- The actual owned Window positions coincide with the full register's suffix positions. -/
lemma windowPositions :
    (Load.windowBank base w capacity baseCount empty).canonicalPositions
      (Initialization.windowLayout w) (window_wires base w capacity baseCount empty) =
    UnitaryCircuit.placedBinarySuffixPosition (RuntimeWorkspace.encoding w)
      (Window.encoding (w + 1)) (context base w capacity baseCount empty).quantumLayout
      (complete_wires base w capacity baseCount empty) := by
  apply Function.Embedding.ext
  intro index
  apply (context base w capacity baseCount empty).quantumLayout.position_eq_of_identity_eq
  apply congrArg QuantumWire.identity
  rw [(Load.windowBank base w capacity baseCount empty).canonicalPositions_wire]
  exact (wireAtCorrespondingPosition
    (QubitLayout.canonical (prefixEncoding w).width).toQuantum
    (context base w capacity baseCount empty).quantumLayout
    (complete_wires base w capacity baseCount empty)
    (Fin.natAdd (RuntimeWorkspace.encoding w).width index)).symm

end
end Factory.Prepared.Seed
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
