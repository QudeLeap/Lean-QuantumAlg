/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Seed.Scope
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Seed.Context

/-!
# Identification of the restored seed operator with the original physical word

The unrestricted allocator equation applies to every stored value. For a
nontrivial modulus its full operator is precisely the original modulus-sized
seed, embedded in the same complete runtime context. The width bound follows
from the actual typed operand; no independent placement certificate is needed.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed

noncomputable section

open Execution ClassicalWorkspace Gate.ClassicalMask
open MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

variable {ctx : RuntimeCtx .quantum}

private lemma bank_underPrefix_refl (bank : OwnedBank ctx) :
    bank.underPrefix (WorkspacePrefix.refl ctx) = bank := by
  cases bank
  rfl

private lemma target_underPrefix_refl {width : Nat} (target : OwnedTarget ctx width) :
    target.underPrefix (WorkspacePrefix.refl ctx) = target := by
  cases target
  rfl

/-- The restored full-context operator is the original physical seed at the actual modulus. -/
lemma storedOperator_original_program (w : Nat) (bank : OwnedBank ctx)
    (physical : QubitLayout (Window.encoding (w + 1)).width)
    (sameBank : physical.toQuantum.wires = bank.layout.wires)
    (input : CInputRef ctx (.unsignedWord (w + 1))) (store : Store ctx)
    (nontrivial : 1 < (store.read input).toNat)
    (environment : OracleModel.empty.Interpretation) :
    storedOperator w bank physical sameBank input environment store =
      (UnitaryCircuit.placeAt
        (QubitLayout.canonical (Window.encoding (w + 1)).width).toQuantum ctx.quantumLayout
        (bank.canonicalPositions physical sameBank)
        (bank.canonicalPositions_dimensions physical sameBank)
        (Window.suffixProgram (w + 1)
          (ControlledResidentWidthPlacement.place (modulus_width w input store)
            (ControlledResidentSeed.program (store.read input).toNat.size
              (modulus_size_positive w input store nontrivial)
              (ControlledResidentSeed.tail (store.read input).toNat))))).matrix environment := by
  have sameMask :
      (fun index : Fin 4 =>
        if index.val < 3 then (store.read input).toNat.testBit index.val else true) =
      (fun index => (ResidentSeed.constant
        (ControlledResidentSeed.tail (store.read input).toNat)).val.testBit index.val) := by
    funext index
    exact (constant_read (store.read input).toNat nontrivial index).symm
  dsimp only [storedOperator]
  rw [sameMask]
  have original := original_seed_context_operator w (store.read input).toNat.size
    (modulus_width w input store) (modulus_size_positive w input store nontrivial)
    (ControlledResidentSeed.tail (store.read input).toNat) bank physical sameBank
    (WorkspacePrefix.refl ctx) environment
  simpa only [bank_underPrefix_refl, target_underPrefix_refl] using original.symm

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed
