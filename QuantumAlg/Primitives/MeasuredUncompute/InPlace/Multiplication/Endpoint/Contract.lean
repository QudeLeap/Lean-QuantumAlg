/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.MeasuredUncompute.InPlace.Multiplication.Endpoint.Execution
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Multiplication.Endpoint.Execution
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Endpoint.Budget.Syntax
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Endpoint.Budget.Literals
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Endpoint.Size
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Preparation.LiteralSeed
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Native.ForwardBudgetSyntax
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Native.Budget
import all QuantumAlg.Primitives.MAU.Multiplication.VariableGidney.Resources
import all QuantumAlg.Primitives.MeasuredUncompute.Native.Product.Selection
import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Reset.Resources
import all QuantumAlg.Components.Encoded.BitGates.Resources
import all QuantumAlg.Core.Execution.Preparation.Resources
import all QuantumAlg.Core.Base.Accounting.ResourcePool
import QuantumAlg.Util.Entrypoint.Bootstrap
import all QuantumAlg.Util.Entrypoint.Literal.Nat
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Requirement
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Restoration
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Multiplication.Resources
import all QuantumAlg.Core.Execution.Borrowed.Preservation

/-!
# Complete measured in-place modular multiplication

The actual fixed preparation, native arithmetic, Z writes, stored-value
correction and final swap belong to one execution. The independent target
prescribes the complete original two-word arithmetic beside every restored
auxiliary bit and arbitrary external reference. Retained outcomes remain
actual finite classical cells in the complete Output.
-/

namespace QuantumAlg.MeasuredUncompute.InPlaceMultiplication

noncomputable section

open Execution MAU.Inversion.SharedEEA

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Independent complete-state contract for measured in-place multiplication.

**Input.**

A prime modulus p is a compilation parameter and n=size(p).
The two owned n-qubit words X,Y have any normalized coherent or mixed
joint state supported on 0<X<p and 0<=Y<p. All external-reference
extensions are admitted, including Y=0 and p=2. No auxiliary preparation,
measurement outcome or computed inverse is supplied by the caller.

**Output.**

Preserve X and replace Y by X*Y modulo p. The
full independent target restores the actually prepared A=0 and fixed
shared-EEA auxiliary state, retaining every reference matrix entry. Output
lists all live systems and reads the n actual finite Z-result cells.
The state promise aggregates these outcomes without dropping any quantum
system or claiming that listing resources proves their restoration.

**Resource budget.**

The independent native allowance is
one fixed preparation and its X seed followed by
the proved EEA, product, measured-reset, selected product-correction and
swap component bounds in actual execution order. Resident and owned
auxiliary capacity are each 3*n+4*size(n)+11 qubits plus n retained
classical bits. Unit-event depth is at most
the serial sum displayed in the problem, including preparation and
measurement-to-correction dependencies. These are upper bounds for the
actual finite implementation. Static size covers both stored feedback arms.

**Success.**

The complete independent state requirement holds with
probability one. Every actual stored result is accepted and remains
available to subsequent classical reads.

**Source.**

The measured arithmetic sequence and shared frame are
[LYL+26, sec_point_add/sec_point_add.tex:119-122], with the original
arithmetic domain in [LYL+26, sec_point_add/sec_point_add.tex:24-36].
The joint density interpretation uses [dW19, qcnotes.tex:5381,5394,5405].
-/
public def problem (modulus : Nat) (prime : Nat.Prime modulus) :
    Problem (.quantum AlgorithmGate.model .empty)
      (inputContext modulus.size) (outputContext modulus.size)
      (.fixedVector modulus.size (.finite 2)) :=
  let width := modulus.size
  let capacity := (width + 6) + (4 * width.size + 5)
  let forward : Nat := literalNatLeft% literal_inPlaceBound, width
  let stage : Nat := literalNatLeft% literal_stageBound, width
  let seedCount : Nat := literalNatRight% literal_inPlaceSeedCount, modulus
  let productSize := width * (2 * stage + 2)
  let alphabet := ResourcePool.ofList (model := .quantum AlgorithmGate.model .empty)
    [.gate .singleQubit, .gate .cnot, .gate .toffoli]
  let inverse := ResourcePool.scale forward alphabet
  let product := ResourcePool.scale width (ResourcePool.scale stage alphabet)
  let single := ResourcePool.singleton (model := .quantum AlgorithmGate.model .empty)
    (.gate .singleQubit)
  let widthSingle := ResourcePool.scale width single
  let reset := widthSingle +
    (ResourcePool.scale width (ResourcePool.singleton (model := .quantum AlgorithmGate.model .empty)
      (.measurement (2 : ℕ+))) + widthSingle)
  let correction := product + (widthSingle + product)
  let swap := ResourcePool.scale (3 * width)
    (ResourcePool.singleton (model := .quantum AlgorithmGate.model .empty) (.gate .cnot))
  let inputPreparation := ResourcePool.scale capacity
    (ResourcePool.singleton (model := .quantum AlgorithmGate.model .empty) (.preparation (2 : ℕ+)))
  let inputSeed := ResourcePool.scale seedCount single
  let inverseDepth := 3 * forward
  let productDepth := 3 * (width * stage)
  let correctionDepth := productDepth + (width + productDepth)
  let resetDepth := 1 + 2 * width
  let swapDepth := if width = 0 then 0 else 3
  let space := SpacePool.ofCounts
    [(.classicalBits, width), (.quantumSystems 2, 3 * width + 4 * width.size + 11)]
  { Witness := Unit
    valid := fun _ _ => InPlaceDomain.valid modulus
    initialization := fun _ _ _ => True
    accepts := fun _ _ _ _ => True
    successLB := fun _ _ => ⟨1, le_rfl⟩
    states := fun _ _ => [InPlaceRequirement.requirement .multiplication modulus prime]
    resources :=
      { events := inputPreparation + inputSeed +
          (product + (reset + (inverse + (correction + (inverse + swap)))))
        resident := space
        auxiliary := space
        codeSize := 2 * capacity + 18 * width + 43 + 4 * forward + productSize +
          (21 + 10 * width + 3 * productSize) }
    quantumTimeLimit := 1 + capacity + (productDepth + (resetDepth + (inverseDepth +
      (correctionDepth + (inverseDepth + swapDepth))))) }

private lemma literal_events (modulus : Nat) (prime : Nat.Prime modulus) :
    (problem modulus prime).resources.events = InPlaceMultiplicationResources.events modulus := by
  rw [InPlaceMultiplicationResources.events,
    ZeroPreparation.zeroPreparation_uniform_cost AlgorithmGate.model .empty
      (InputPreparation.auxiliaryLayout modulus.size) 2 (by intro index; rfl),
    literal_inPlaceSeedCount]
  rfl

private lemma literal_space (modulus : Nat) (prime : Nat.Prime modulus) :
    (problem modulus prime).resources.resident = InPlaceDivisionResources.space modulus.size := by
  change SpacePool.ofCounts _ = _
  ext axis
  cases axis <;> simp [InPlaceDivisionResources.space, OwnedQubits.space,
    SpacePool.spacePool_apply_ofCounts, SpacePool.ofShape, show Nat.clog 2 2 = 1 by decide]

private lemma literal_depth (modulus : Nat) (prime : Nat.Prime modulus) :
    (problem modulus prime).quantumTimeLimit =
      InPlaceMultiplicationResources.depthBound modulus.size := by
  let width := modulus.size
  change (problem modulus prime).quantumTimeLimit = InPlaceMultiplicationResources.depthBound width
  rw [InPlaceMultiplicationResources.depthBound, InPlaceMultiplicationResources.bodyDepth,
    literal_inPlaceNative_card, literal_productNative_card, literal_correctionNative_card]
  rfl

/-- The same actual run meets the independent full-state, restoration and resource contract. -/
@[entrypoint] public theorem main (modulus : Nat) (prime : Nat.Prime modulus) :
    ∃ candidate, Algorithm.Solves (allowAllocation := true) candidate (problem modulus prime) := by
  refine ⟨algorithm modulus prime, ?_⟩
  constructor
  · intro environment _witness Reference input _valid _initial
    apply le_of_eq
    symm
    apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
    intro _pair _supported
    trivial
  · intro environment _witness Reference input valid _initial requirement present
    have same : requirement = InPlaceRequirement.requirement .multiplication modulus prime :=
      List.mem_singleton.mp present
    subst requirement
    exact InPlaceRequirement.multiplication_holds modulus prime (output modulus.size) input valid
  · intro environment _witness Reference input _valid _initial
    change Execution.observeBorrowedAfter (code modulus prime) Reference
      ((code modulus prime).execute environment Reference
        (input.state.mapClassical (fun value => (value.1, (value.2, value.1))))) =
      Execution.observeBorrowed Reference input.state
    refine (InPlaceRestoration.multiplication_restored modulus prime
      (input.state.mapClassical fun value => (value.1, (value.2, value.1)))).trans ?_
    refine Eq.trans ?_ (Execution.observeBorrowed_mapClassical input.state
      (fun value => (value.1, (value.2, value.1))) (fun _ => rfl))
    apply congrArg (Execution.observeBorrowed Reference)
    exact ExecutionState.executionState_mapClassical_congr_decision _ _ _
      (fun _ => rfl) _ _
  · intro _environment _witness _Reference _input _valid _initial path _supported
    rw [literal_events]
    exact InPlaceMultiplicationResources.event_budget modulus prime path
  · intro _environment _witness _Reference _input _valid _initial path _supported
    rw [literal_space]
    exact InPlaceMultiplicationResources.resident modulus prime path
  · intro _environment _witness _Reference _input _valid _initial path _supported
    change _ ≤ (problem modulus prime).resources.resident
    rw [literal_space]
    exact InPlaceMultiplicationResources.auxiliary modulus prime path
  · intro _environment _witness _Reference _input _valid _initial path _supported
    apply (Circuit.quantumTime_le_unitDepth _ _).trans
    rw [literal_depth]
    exact InPlaceMultiplicationResources.depth modulus prime path
  · exact InPlaceSize.multiplication_size_le modulus prime

end

end QuantumAlg.MeasuredUncompute.InPlaceMultiplication
