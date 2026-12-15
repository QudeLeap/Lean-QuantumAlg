/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Kernel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Resources.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Reflection.Sparse.Fast.Resources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Polynomial

/-! # Independent field arithmetic allowances, including the actual controlled inversion -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost

open Execution Call Call.Sparse.Parameters
open MAU.Inversion.SharedEEA.Scanned

noncomputable section

/-- Separate the arithmetic facts from placement, windows and repetition. -/
structure Rates where
  kernel : Kernel
  gates : Kind → AlgorithmGate.Coordinate → Nat → Nat
  time : Kind → Nat → Nat
  reflection : Charge
  reflectionTime : Nat

/-- Each supplied numerical fact is proved on every placement of the generated program. -/
structure Certified (p : Arithmetic.Sparse.Parameters) (w : Nat) (r : Rates) : Prop where
  width : Arithmetic.Sparse.width p = w
  kernel : Valid p r.kernel
  gates : ∀ {ctx : RuntimeCtx .quantum} (slot : Call.Sparse.Parameters p w ctx) kind c,
    NativeResources.bound slot kind c ≤ r.gates kind c slot.width
  time : ∀ {ctx : RuntimeCtx .quantum} (slot : Call.Sparse.Parameters p w ctx) kind,
    NativeResources.timeBound slot kind ≤ r.time kind slot.width
  reflect : ∀ (within : Arithmetic.Sparse.width p ≤ w) (c : AlgorithmGate.Coordinate),
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate c)
      (Reflection.Sparse.fastProgram p within).eventCost = r.reflection c
  reflectTime : ∀ within : Arithmetic.Sparse.width p ≤ w,
    (Reflection.Sparse.fastProgram p within).evaluatedEventDepth
      Resource.Event.quantumDuration = r.reflectionTime

variable {p : Arithmetic.Sparse.Parameters} {w : Nat} {ctx : RuntimeCtx .quantum}
  (slot : Call.Sparse.Parameters p w ctx)

private lemma eea_card :
    (ControlledResidentNormal.program (Arithmetic.Sparse.modulus p)
      slot.nontrivial).eventCost.card ≤ ControlledParallel.eventLimit
        (Arithmetic.Sparse.modulus p) := by
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost,
    ControlledResidentNormal.program_eventTrace, ControlledResident.program_eventTrace,
    UnitaryCircuit.ofList_eventTrace_eq_eventCost]
  exact ControlledParallel.program_card_le _ _

variable (kernel : Kernel) (within : Arithmetic.Sparse.width p ≤ w)

/-- Compute scalar allowances from the field, bit counts and independently proved kernel. -/
def rates : Rates where
  kernel := kernel
  gates kind c := NativeResources.gateAllowance w
    (ControlledParallel.eventLimit (Arithmetic.Sparse.modulus p)) (kernel.product w c) kind c
  time := NativeResources.timeAllowance w
    (ControlledParallel.eventLimit (Arithmetic.Sparse.modulus p)) (kernel.productTime w)
  reflection
    | .toffoli => w + 10 * (w - 1) + 2 * (w - 2)
    | .cnot => 2 * Reflection.Sparse.fastOnes p within + w
    | .singleQubit => 0
  reflectionTime := Reflection.Sparse.fastTime p within

lemma certified (eq : Arithmetic.Sparse.width p = w) (cost : Valid p kernel) :
    Certified p w (rates kernel within) where
  width := eq
  kernel := cost
  gates := by
    intro ctx slot kind c
    have inversion : NativeResources.eeaCount slot c ≤
        ControlledParallel.eventLimit (Arithmetic.Sparse.modulus p) :=
      (Multiset.count_le_card _ _).trans (eea_card slot)
    have product := cost.product slot.odd c
    rw [eq] at product
    exact NativeResources.bound_le_allowance slot kind c inversion product
  time := by
    intro ctx slot kind
    have inversion : NativeResources.eeaTime slot ≤
        ControlledParallel.eventLimit (Arithmetic.Sparse.modulus p) :=
      (UnitaryCircuit.actual_quantumTime_le_card _).trans (eea_card slot)
    have product := cost.productTime slot.odd
    rw [eq] at product
    exact NativeResources.timeBound_le_allowance slot kind inversion product
  reflect := by
    intro fits c
    cases c with
    | toffoli => exact Reflection.Sparse.fastProgram_toffoli_count p fits
    | cnot => exact Reflection.Sparse.fastProgram_cnot_count p fits
    | singleQubit => exact Reflection.Sparse.fastProgram_x_count p fits
  reflectTime := Reflection.Sparse.fastProgram_quantumTime p

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost
