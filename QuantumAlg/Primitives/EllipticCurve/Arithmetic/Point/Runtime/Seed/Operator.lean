/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Seed.Allocated
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Physical

/-!
# The original seed mask on the actual complete physical register

The actual four loaded cells select the original resident seed constant. The
operator acts at the supplied bank's real target positions and retains every
other system, including a separately owned runtime workspace and arbitrary
caller spectators. No initial value of a copied cell or quantum target is used.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed

noncomputable section

open Execution ClassicalWorkspace Gate.ClassicalMask
open MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

variable {outer inner : RuntimeCtx .quantum} {services : ClassicalOracleModel}

/-- The actual loaded correction is the original four-bit native seed on the full caller bank. -/
lemma loaded_operator_original_constant (w : Nat)
    (input : CInputRef outer (.unsignedWord (w + 1))) (target : OwnedTarget inner 4)
    (cells : Cells inner (copyShapes 4)) (distinct : cells.Distinct)
    (transport : Transport outer inner) (separated : cells.TransportSeparated transport)
    (caller : Store outer) (store : Store inner) (reads : transport.ReadsAs caller store)
    (nontrivial : 1 < (caller.read input).toNat)
    (environment : OracleModel.empty.Interpretation) :
    allocatedSelectedOperator target cells distinct environment
        (loadBitsRecord (model := .quantum AlgorithmGate.model .empty BitWord.model services)
          w (transport.liftInput input) (workspaceBit cells) store).1 =
      target.nativeMaskOperator environment (fun index =>
        (ResidentSeed.constant (ControlledResidentSeed.tail (caller.read input).toNat)).val.testBit
          index.val) := by
  refine (allocatedSelectedOperator_eq_nativeMaskOperator target cells distinct environment _).trans
    (congrArg (target.nativeMaskOperator environment) ?_)
  funext index
  exact allocatedLoadBits_original_constant (services := services)
    w input cells distinct transport separated caller store reads nontrivial index

/-- The actual Window entry selects the same complete operator through a real classical prefix. -/
lemma loaded_window_operator_original_constant (w : Nat) (bank : OwnedBank outer)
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
      target.nativeMaskOperator environment (fun index =>
        (ResidentSeed.constant (ControlledResidentSeed.tail (caller.read input).toNat)).val.testBit
          index.val) :=
  loaded_operator_original_constant (services := services) w input _ cells distinct transport
    separated caller store reads nontrivial environment

/-- The four native targets retain their original complete Window wires inside the full context. -/
lemma window_target_context_wire (w : Nat) (bank : OwnedBank outer)
    (physical : QubitLayout (Window.encoding (w + 1)).width)
    (sameBank : physical.toQuantum.wires = bank.layout.wires)
    (extension : WorkspacePrefix outer inner) (index : Fin 4) :
    let target := (bank.wordTarget physical sameBank
      (windowTarget (w + 1) (Nat.size_pos.mpr (Nat.zero_lt_succ w)))
      (windowTarget_distinct (w + 1) (Nat.size_pos.mpr (Nat.zero_lt_succ w)))).underPrefix extension
    inner.quantumLayout.wire (target.contextPosition index) =
      physical.toQuantum.wire
        ((windowTarget (w + 1) (Nat.size_pos.mpr (Nat.zero_lt_succ w))).bit index).wire := by
  let target := bank.wordTarget physical sameBank
    (windowTarget (w + 1) (Nat.size_pos.mpr (Nat.zero_lt_succ w)))
    (windowTarget_distinct (w + 1) (Nat.size_pos.mpr (Nat.zero_lt_succ w)))
  exact ((target.underPrefix extension).ownedTarget_contextPosition_wire index).trans
    (bank.wordTarget_sameTargets physical sameBank _ _ index).symm

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed
