/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Placement

/-!
# Ordinary runtime query addition on every complete bank label

The program places the existing padded controlled modular addition at its
real p/A/target coordinates and the actual E/W systems. The inactive branch
is the identity on every label, without a zero-padding or residue assumption.
Active canonical addition restores the modulus, source, reduction work,
both borrowed bits, control and entire physical complement. All native
events retain their original order and every resource coordinate is charged.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition

noncomputable section

open EncodedBit

variable (w : Nat) (ports : PortAssignment)

/-- Exactly the existing controlled padded sum, on actual existing subsystem wires. -/
def program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (RuntimeWorkspace.prefixEncoding w (w + 1)).width).toQuantum :=
  (subsystem w ports).program (source_total w) (RuntimeNative.target_total w (w + 1))
    (MAU.ModularAddition.RuntimeModulus.Controlled.program (w + 1))

/-- Complete physical action; the unchanged complement remains part of the full label. -/
def step (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :=
  (placement w ports).step (fun pair =>
    ((if pair.1.2.1 then
        MAU.ModularAddition.RuntimeModulus.arithmeticBody (w + 1) pair.1.1 else pair.1.1,
      pair.1.2), pair.2)) state

/-- The actual placed native circuit realizes this action with exact phases on all basis labels. -/
lemma realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (RuntimeWorkspace.prefixEncoding w (w + 1))
      (program w ports) environment (step w ports) := by
  have actual := (subsystem w ports).program_realizes (source_total w)
    (RuntimeNative.target_total w (w + 1))
    (MAU.ModularAddition.RuntimeModulus.Controlled.program_realizes (w + 1) environment)
  exact actual

/-- Grouping the true output keeps every original complementary quantum coordinate. -/
lemma grouped_step (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (placement w ports).grouping (step w ports state) =
      let original := (placement w ports).grouping state
      ((if original.1.2.1 then
          MAU.ModularAddition.RuntimeModulus.arithmeticBody (w + 1) original.1.1
        else original.1.1, original.1.2), original.2) := by
  unfold step FullPlacement.step
  rw [Equiv.apply_symm_apply]

/-- Inactive E retains arbitrary source, target, high payloads, flags and all workspace contents. -/
lemma inactive (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1))
    (disabled : ((placement w ports).grouping state).1.2.1 = false) :
    step w ports state = state := by
  apply (placement w ports).grouping.injective
  rw [grouped_step]
  dsimp only
  rw [disabled]
  rfl

/-- Canonical selected addition restores every original source system and the full complement. -/
lemma canonical (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1))
    (p a b : Fin (2 ^ (w + 1))) (borrowed work : Bool)
    (source : ((placement w ports).grouping state).1 =
      (((p, ((a, b), false)), borrowed), (true, work)))
    (aBound : a.val < p.val) (bBound : b.val < p.val)
    (padded : 2 * p.val ≤ 2 ^ (w + 1)) :
    (placement w ports).grouping (step w ports state) =
      ((((p, ((a, MAU.ModularAddition.RuntimeModulus.sumWord p a b (by omega)), false)),
        borrowed), (true, work)), ((placement w ports).grouping state).2) := by
  have actual := MAU.ModularAddition.RuntimeModulus.body_canonical_label
    (w + 1) p a b borrowed aBound bBound padded
  have arithmetic := (MAU.ModularAddition.RuntimeModulus.body_step (w + 1)
    ((p, ((a, b), false)), borrowed)).symm.trans actual
  rw [grouped_step]
  dsimp only
  rw [source]
  exact congrArg (fun root => ((root, (true, work)), ((placement w ports).grouping state).2))
    arithmetic

/-- Placement emits every original elementary event in its original order. -/
lemma eventTrace : (program w ports).eventTrace =
    (MAU.ModularAddition.RuntimeModulus.Controlled.program (w + 1)).eventTrace :=
  (subsystem w ports).program_eventTrace (source_total w)
    (RuntimeNative.target_total w (w + 1))
    (MAU.ModularAddition.RuntimeModulus.Controlled.program (w + 1))

/-- Identity padding and physical placement preserve the exact native event pool. -/
lemma eventCost : (program w ports).eventCost =
    (MAU.ModularAddition.RuntimeModulus.Controlled.program (w + 1)).eventCost := by
  have actual := congrArg
    (ResourcePool.ofList (model := .quantum AlgorithmGate.model .empty)) (eventTrace w ports)
  simpa only [UnitaryCircuit.ofList_eventTrace_eq_eventCost] using actual

/-- Every native dependency duration is preserved by the same physical placement. -/
lemma evaluatedEventDepth (duration : Resource.Event (.quantum AlgorithmGate.model .empty) → Nat) :
    (program w ports).evaluatedEventDepth duration =
      (MAU.ModularAddition.RuntimeModulus.Controlled.program (w + 1)).evaluatedEventDepth
        duration :=
  (subsystem w ports).program_evaluatedEventDepth (source_total w)
    (RuntimeNative.target_total w (w + 1))
    (MAU.ModularAddition.RuntimeModulus.Controlled.program (w + 1)) duration

/-- The placed ordinary sum pays the full controlled native budget on the retained ambient bank. -/
lemma resources :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
        (program w ports).eventCost =
      MAU.ModularAddition.RuntimeModulus.Controlled.toffoliBudget w ∧
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
        (program w ports).eventCost = 1 ∧
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
        (program w ports).eventCost = 0 ∧
    (program w ports).evaluatedEventDepth Resource.Event.quantumDuration =
      MAU.ModularAddition.RuntimeModulus.Controlled.toffoliBudget w + 1 := by
  have original := MAU.ModularAddition.RuntimeModulus.Controlled.resources w
  rw [eventCost, evaluatedEventDepth]
  exact ⟨original.1, original.2.1, original.2.2.1, original.2.2.2.1⟩

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition
