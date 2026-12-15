/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax.Size
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Physical
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Program
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Construction
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Context
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Resources
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Stage.Tail
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.Lattice.Fold

/-! # Static size of both original measured exponent streams -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured

open Execution MAU.Multiplication.Gidney.Measured

noncomputable section

private def arithmeticWordSize {width : Nat} (wide : 2 ≤ width)
    (modulus : BitVec width) (coefficient : (ZMod modulus.toNat)ˣ) : Nat :=
  MAU.Addition.Gidney.Measured.Instruction.wordSize
    ((Physical.layout width).multiplicationWord wide modulus (coefficient : ZMod modulus.toNat).val
      ((coefficient⁻¹ : (ZMod modulus.toNat)ˣ) : ZMod modulus.toNat).val)

private def arithmeticLimit {width : Nat} (modulus : BitVec width)
    (unit : (ZMod modulus.toNat)ˣ) (bits : Nat) : Nat :=
  if wide : 2 ≤ width then
    Finset.univ.sup fun position : Fin bits =>
      arithmeticWordSize wide modulus (unit ^ (2 ^ position.rev.val))
  else 0

private def stageLimit {width : Nat} (modulus : BitVec width)
    (unit : (ZMod modulus.toNat)ˣ) (bits : Nat) : Nat :=
  arithmeticLimit modulus unit bits + 6 * bits + 16

private def exponentLimit {width : Nat} (modulus : BitVec width)
    (unit : (ZMod modulus.toNat)ˣ) (bits : Nat) : Nat :=
  1 + bits * (1 + stageLimit modulus unit bits)

/-- Both full original exponent words count their complete arithmetic and feedback syntax. -/
def memberSizeLimit (m ell : Nat) {width : Nat} (modulus : BitVec width)
    (generator target : (ZMod modulus.toNat)ˣ) : Nat :=
  1 + exponentLimit modulus generator (ell + m) + exponentLimit modulus target⁻¹ ell

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (m ell width : Nat)

private lemma arithmetic_size_le (wide : 2 ≤ width) (modulus : BitVec width)
    (coefficient : (ZMod modulus.toNat)ˣ) :
    (arithmetic base noQuantum m ell width wide modulus coefficient).size ≤
      arithmeticWordSize wide modulus coefficient := by
  unfold arithmetic Layout.multiplicationCircuit arithmeticWordSize
  apply MAU.Addition.Gidney.Measured.Instruction.wordCircuit_size_le

private lemma stage_size_le (wide : 2 ≤ width) (inverse : Bool) {bits : Nat}
    (outputs : Fin bits →
      CWriteRef (context base noQuantum m ell width) (.finite 2))
    (modulus : BitVec width) (unit : (ZMod modulus.toNat)ˣ)
    (position : Fin bits) :
    (stage base noQuantum m ell width wide inverse outputs modulus unit position).size ≤
      stageLimit modulus unit bits := by
  let power := unit ^ (2 ^ position.rev.val)
  let mulWord := arithmetic base noQuantum m ell width wide modulus power
  let tail := stageTail base noQuantum m ell width inverse outputs position
  have product : mulWord.size ≤ arithmeticLimit modulus unit bits := by
    have word := arithmetic_size_le base noQuantum m ell width wide modulus power
    rw [arithmeticLimit, dite_eq_left wide]
    exact word.trans (Finset.le_sup
      (f := fun index : Fin bits => arithmeticWordSize wide modulus (unit ^ (2 ^ index.rev.val)))
      (Finset.mem_univ position))
  have suffix : tail.size ≤ 6 * position.val + 12 :=
    Runtime.Stage.stageTail_size_le base noQuantum m ell width inverse outputs position
  let first : Circuit model (context base noQuantum m ell width)
      (context base noQuantum m ell width) false :=
    .unitary (single base noQuantum m ell width Gate.HOp)
  have initial : first.size = 2 := rfl
  have valid := position.isLt
  change (first.seq (mulWord.seq tail)).size ≤ _
  rw [Circuit.circuit_seq_size, Circuit.circuit_seq_size, initial]
  unfold stageLimit
  omega

private lemma exponentSuffix_size_le (wide : 2 ≤ width) (inverse : Bool) {bits : Nat}
    (outputs : Fin bits →
      CWriteRef (context base noQuantum m ell width) (.finite 2))
    (modulus : BitVec width) (unit : (ZMod modulus.toNat)ˣ)
    (remaining position : Nat) (bounded : position + remaining ≤ bits) :
    (exponentSuffix base noQuantum m ell width wide inverse outputs modulus unit
      remaining position bounded).size ≤ 1 + remaining * (1 + stageLimit modulus unit bits) := by
  induction remaining generalizing position with
  | zero =>
      simpa only [exponentSuffix, Circuit.circuit_id_size, Nat.zero_mul, Nat.add_zero]
        using (Nat.le_refl 1)
  | succ remaining ih =>
      let current : Fin bits := ⟨position, by omega⟩
      let head := stage base noQuantum m ell width wide inverse outputs modulus unit current
      let suffix := exponentSuffix base noQuantum m ell width wide inverse outputs modulus unit
        remaining (position + 1) (by omega)
      have headLimit : head.size ≤ stageLimit modulus unit bits :=
        stage_size_le base noQuantum m ell width wide inverse outputs modulus unit current
      have tailLimit : suffix.size ≤ 1 + remaining * (1 + stageLimit modulus unit bits) :=
        ih (position + 1) (by omega)
      change (head.seq suffix).size ≤ _
      rw [Circuit.circuit_seq_size, Nat.add_mul, Nat.one_mul]
      omega

/-- The same physical member fits its source-word-based independent static allowance. -/
lemma member_size_le (wide : 2 ≤ width) (modulus : BitVec width)
    (generator target : (ZMod modulus.toNat)ˣ) :
    (member base noQuantum m ell width wide modulus generator target).size ≤
      memberSizeLimit m ell modulus generator target := by
  have first :
      (exponentCode base noQuantum m ell width wide true
        (firstCell base noQuantum m ell width) modulus generator).size ≤
        exponentLimit modulus generator (ell + m) :=
    exponentSuffix_size_le base noQuantum m ell width wide true
      (firstCell base noQuantum m ell width) modulus generator (ell + m) 0 (by simp)
  have second :
      (exponentCode base noQuantum m ell width wide true
        (secondCell base noQuantum m ell width) modulus target⁻¹).size ≤
        exponentLimit modulus target⁻¹ ell :=
    exponentSuffix_size_le base noQuantum m ell width wide true
      (secondCell base noQuantum m ell width) modulus target⁻¹ ell 0 (by simp)
  rw [member, Circuit.circuit_seq_size]
  exact Nat.add_le_add (Nat.add_le_add_left first 1) second

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured
