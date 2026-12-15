/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Seed.Values
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Read

/-! # Seed values from the actual allocator's four independent cells -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed

noncomputable section

open Execution ClassicalWorkspace Gate.ClassicalMask ClassicalRoutines
open MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

variable {outer inner : RuntimeCtx .quantum} {services : ClassicalOracleModel}

/-- Actual allocator separation gives all four seed values and preserves every caller operand. -/
lemma allocatedLoadBits_values (w : Nat) (input : CInputRef outer (.unsignedWord (w + 1)))
    (cells : Cells inner (copyShapes 4)) (distinct : cells.Distinct)
    (transport : Transport outer inner) (separated : cells.TransportSeparated transport)
    (store : Store inner) :
    (∀ index,
      ((loadBitsRecord (model := .quantum AlgorithmGate.model .empty BitWord.model services)
        w (transport.liftInput input) (workspaceBit cells) store).1.read
          (BitWidth.Size.readBit
            (model := .quantum AlgorithmGate.model .empty BitWord.model services)
            (workspaceBit cells index))).toBool =
            if index.val < 3 then (store.read (transport.liftInput input)).toNat.testBit index.val
            else true) ∧
    (∀ {shape : CShape} (observed : CInputRef outer shape),
      (loadBitsRecord (model := .quantum AlgorithmGate.model .empty BitWord.model services)
        w (transport.liftInput input) (workspaceBit cells) store).1.read
          (transport.liftInput observed) = store.read (transport.liftInput observed)) := by
  have avoids : ∀ {shape : CShape} (observed : CInputRef outer shape) (index : Fin 4),
      (workspaceBit cells index).key ∉ (transport.liftInput observed).storageKeys := by
    intro shape observed index
    exact Cells.workspaceCells_transportSeparated_avoids_of_mem cells transport separated
      (workspaceCells_refAt_key_mem_keys (fun _ : Fin 4 => CShape.bit) cells index) observed
  constructor
  · exact (loadBitsRecord_values
      (model := .quantum AlgorithmGate.model .empty BitWord.model services)
      w (transport.liftInput input) (workspaceBit cells)
      (workspaceCells_refAt_key_injective (fun _ : Fin 4 => CShape.bit) cells distinct)
      (avoids input) store).1
  · intro shape observed
    exact loadBitsRecord_preserves_read
      (model := .quantum AlgorithmGate.model .empty BitWord.model services)
      w (transport.liftInput input) (workspaceBit cells)
      (transport.liftInput observed) (avoids observed) store

/-- The original modulus determines the mask at the same actual workspace entry relation. -/
lemma allocatedLoadBits_readsAs (w : Nat) (input : CInputRef outer (.unsignedWord (w + 1)))
    (cells : Cells inner (copyShapes 4)) (distinct : cells.Distinct)
    (transport : Transport outer inner) (separated : cells.TransportSeparated transport)
    (caller : Store outer) (store : Store inner) (reads : transport.ReadsAs caller store) :
    (∀ index,
      ((loadBitsRecord (model := .quantum AlgorithmGate.model .empty BitWord.model services)
        w (transport.liftInput input) (workspaceBit cells) store).1.read
          (BitWidth.Size.readBit
            (model := .quantum AlgorithmGate.model .empty BitWord.model services)
            (workspaceBit cells index))).toBool =
            if index.val < 3 then (caller.read input).toNat.testBit index.val else true) ∧
    transport.ReadsAs caller
      (loadBitsRecord (model := .quantum AlgorithmGate.model .empty BitWord.model services)
        w (transport.liftInput input) (workspaceBit cells) store).1 := by
  have actual := allocatedLoadBits_values (services := services)
    w input cells distinct transport separated store
  constructor
  · intro index
    exact (actual.1 index).trans (by rw [reads input])
  · intro shape observed
    exact (actual.2 observed).trans (reads observed)

/-- The four actual cells hold the original seed mask of the stored nontrivial modulus. -/
lemma allocatedLoadBits_original_constant (w : Nat)
    (input : CInputRef outer (.unsignedWord (w + 1)))
    (cells : Cells inner (copyShapes 4)) (distinct : cells.Distinct)
    (transport : Transport outer inner) (separated : cells.TransportSeparated transport)
    (caller : Store outer) (store : Store inner) (reads : transport.ReadsAs caller store)
    (nontrivial : 1 < (caller.read input).toNat) (index : Fin 4) :
    ((loadBitsRecord (model := .quantum AlgorithmGate.model .empty BitWord.model services)
      w (transport.liftInput input) (workspaceBit cells) store).1.read
        (BitWidth.Size.readBit
            (model := .quantum AlgorithmGate.model .empty BitWord.model services)
            (workspaceBit cells index))).toBool =
          (ResidentSeed.constant
            (ControlledResidentSeed.tail (caller.read input).toNat)).val.testBit index.val :=
  ((allocatedLoadBits_readsAs (services := services)
    w input cells distinct transport separated caller store reads).1 index).trans
      (constant_read (caller.read input).toNat nontrivial index).symm

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed
