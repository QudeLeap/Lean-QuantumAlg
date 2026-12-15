/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Parameters
import all QuantumAlg.Components.Classical.EllipticCurve.Input.Context
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Reflection.Sparse.Fast.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Program

/-! # The original borrowed record and the actual generated prime-field program -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Query.Sparse.Source Sampling.Recovery

noncomputable section

abbrev model := StoredWordInput.model .empty

variable (F : Field) (s : Nat)

abbrev pre := Input.Context.pre .quantum F.w s

abbrev empty : (pre F s).quantumWires = [] := Input.Context.quantumWires .quantum F.w s

abbrev source := Input.Context.reference .quantum F.w s

abbrev post := sparseRetryOutputContext (pre F s) F.w s (empty F s)

/-- No supplied program, table, start point or reflection participates in generation. -/
def run (rounds : Nat) : AlgorithmRun model (pre F s) (post F s rounds) (retryOutputShape s) :=
  hybridRun (pre F s) F.w s (empty F s) F.params F.within F.odd F.nontrivial .empty
    (Reflection.Sparse.fastProgram F.params F.within) (source F s) rounds

/-- Input admissibility binds every positive local block to the specified field. -/
def domain (witness : Input.Witness F.w s)
    (state : ExecutionState (Store (pre F s)) (pre F s).register) : Prop :=
  witness.curve.field.modulus = F.p ∧
    ∀ store, 0 < (state.block store).mass → Input.valid witness (store.read (source F s))

lemma borrowed_bits : (pre F s).residentSpace .classicalBits = 7 * F.w + s + 4 :=
  Input.Context.classicalBits .quantum F.w s

lemma no_borrowed_quantum : (pre F s).borrowedQuantumWires = [] := by
  have kept := (pre F s).borrowedQuantumWires_sublist
  rw [empty F s] at kept
  exact List.sublist_nil.mp kept

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime
