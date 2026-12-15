/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Seed.Carrier
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Seed.Operator
import all QuantumAlg.Components.Gates.ClassicalMask.Bank.Embedding

/-!
# The original seed on the actual retained Window inside the complete runtime

The original intrinsic word is placed through the real carrier, Window and
owned entry. Its full operator agrees with the correction selected by the
actual paid initialization of four classical cells. The final cell is cleared
and inverted. Other entries, including a separately
owned arithmetic workspace, remain arbitrary physical spectators.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed

noncomputable section

open Execution ClassicalWorkspace Gate.ClassicalMask
open MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

variable {outer inner : RuntimeCtx .quantum} {services : ClassicalOracleModel}

/-- The original complete seed word reaches exactly the actual Window entry's four targets. -/
lemma original_seed_context_operator (w small : Nat) (within : small ≤ w + 1)
    (positive : 0 < small.size) (tail : BitVec 3)
    (bank : OwnedBank outer) (physical : QubitLayout (Window.encoding (w + 1)).width)
    (sameBank : physical.toQuantum.wires = bank.layout.wires)
    (extension : WorkspacePrefix outer inner) (environment : OracleModel.empty.Interpretation) :
    let target := (bank.wordTarget physical sameBank
      (windowTarget (w + 1) (Nat.size_pos.mpr (Nat.zero_lt_succ w)))
      (windowTarget_distinct (w + 1) (Nat.size_pos.mpr (Nat.zero_lt_succ w)))).underPrefix extension
    (UnitaryCircuit.placeAt
      (QubitLayout.canonical (Window.encoding (w + 1)).width).toQuantum inner.quantumLayout
      ((bank.underPrefix extension).canonicalPositions physical sameBank)
      ((bank.underPrefix extension).canonicalPositions_dimensions physical sameBank)
      (Window.suffixProgram (w + 1) (ControlledResidentWidthPlacement.place within
        (ControlledResidentSeed.program small positive tail)))).matrix environment =
      target.nativeMaskOperator environment
        (fun index => (ResidentSeed.constant tail).val.testBit index.val) := by
  dsimp only
  rw [UnitaryCircuit.placeAt_matrix,
    window_seed_matrix within positive (Nat.size_pos.mpr (Nat.zero_lt_succ w)),
    Gate.maskedProduct_operatorAt]
  change Gate.maskedProduct inner.quantumLayout .empty Gate.XOp _ _ _ environment =
    Gate.maskedProduct inner.quantumLayout .empty Gate.XOp
      (fun index => ((bank.wordTarget physical sameBank
        (windowTarget (w + 1) (Nat.size_pos.mpr (Nat.zero_lt_succ w)))
        (windowTarget_distinct (w + 1)
          (Nat.size_pos.mpr (Nat.zero_lt_succ w)))).underPrefix extension).contextPosition index)
      _ _ environment
  apply Gate.maskedProduct_congr
  intro index
  exact (bank.underPrefix extension).canonicalPositions_wordTarget physical sameBank
    (windowTarget (w + 1) (Nat.size_pos.mpr (Nat.zero_lt_succ w)))
    (windowTarget_distinct (w + 1) (Nat.size_pos.mpr (Nat.zero_lt_succ w))) index

/-- Actual typed input storage supplies the intrinsic width bound without a caller certificate. -/
private lemma modulus_width (w : Nat) (input : CInputRef outer (.unsignedWord (w + 1)))
    (store : Store outer) : (store.read input).toNat.size ≤ w + 1 :=
  Nat.size_le.mpr (store.read input).toNat_lt

/-- A nontrivial actual modulus supplies the existing intrinsic coefficient-length position. -/
private lemma modulus_size_positive (w : Nat)
    (input : CInputRef outer (.unsignedWord (w + 1))) (store : Store outer)
    (nontrivial : 1 < (store.read input).toNat) : 0 < (store.read input).toNat.size.size :=
  Nat.size_pos.mpr (Nat.size_pos.mpr (by omega))

/-- Paid correction equals the original modulus-sized seed on the full runtime register. -/
lemma loaded_operator_original_program (w : Nat) (bank : OwnedBank outer)
    (physical : QubitLayout (Window.encoding (w + 1)).width)
    (sameBank : physical.toQuantum.wires = bank.layout.wires)
    (input : CInputRef outer (.unsignedWord (w + 1)))
    (cells : Cells inner (copyShapes 4)) (distinct : cells.Distinct)
    (transport : Transport outer inner) (separated : cells.TransportSeparated transport)
    (extension : WorkspacePrefix outer inner)
    (caller : Store outer) (store : Store inner) (reads : transport.ReadsAs caller store)
    (nontrivial : 1 < (caller.read input).toNat)
    (environment : OracleModel.empty.Interpretation) :
    let target := (bank.wordTarget physical sameBank
      (windowTarget (w + 1) (Nat.size_pos.mpr (Nat.zero_lt_succ w)))
      (windowTarget_distinct (w + 1) (Nat.size_pos.mpr (Nat.zero_lt_succ w)))).underPrefix extension
    allocatedSelectedOperator target cells distinct environment
        (loadBitsRecord (model := .quantum AlgorithmGate.model .empty BitWord.model services)
          w (transport.liftInput input) (workspaceBit cells) store).1 =
      (UnitaryCircuit.placeAt
        (QubitLayout.canonical (Window.encoding (w + 1)).width).toQuantum inner.quantumLayout
        ((bank.underPrefix extension).canonicalPositions physical sameBank)
        ((bank.underPrefix extension).canonicalPositions_dimensions physical sameBank)
        (Window.suffixProgram (w + 1)
          (ControlledResidentWidthPlacement.place (modulus_width w input caller)
            (ControlledResidentSeed.program (caller.read input).toNat.size
              (modulus_size_positive w input caller nontrivial)
              (ControlledResidentSeed.tail (caller.read input).toNat))))).matrix environment := by
  exact (loaded_window_operator_original_constant (services := services) w bank physical sameBank
    input cells distinct transport separated extension caller store reads nontrivial
    environment).trans
    (original_seed_context_operator w (caller.read input).toNat.size
      (modulus_width w input caller) (modulus_size_positive w input caller nontrivial)
      (ControlledResidentSeed.tail (caller.read input).toNat) bank physical sameBank
      extension environment).symm

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed
