/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Pool

/-! # Actual per-path counts and unchanged quantum depth of a complete (extra + 3)-bit query -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word

open Execution ClassicalWorkspace Gate.ClassicalMask RuntimeParity.Word

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {extra lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (p : CycleParameters encoding ctx (extra + 3) lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wires : p.physical.toQuantum.wires = bank.layout.wires)
  (roles : ∀ i, (p.parity i).role = .workspace)
  (different : Function.Injective (fun i => (p.parity i).key))
  (results : Function.Injective (fun i => (p.output i).key))
  (separate : ∀ i, (p.output i).key ≠ p.mask.key)

variable (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
  (path : (query (services := services) p bank wires roles different results separate body).Path)

private lemma tail_bounds :
    let tail := restore (services := services) p bank wires roles different
    WordPhase.Bounds extra lowWidth highRemaining (tail.resourcePool path.2.2.2)
      (tail.quantumTime path.2.2.2) :=
  WordPhase.scope_bounds p.frame p.physical p.sameWires
    (lowTarget p bank wires) (ExistingBits.cells _ p.parity roles)
    (ExistingBits.cells_distinct _ p.parity roles different)
    (.storage p.mask.toCStorageRef) p.temporary (splitInputs p.source) path.2.2.2

attribute [local irreducible] Circuit.resourcePool ResourcePool.weightedCount

/-- Count one packed reset, the shared preparation and all address copies and parity folds. -/
lemma query_classical :
    let total := ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((query p bank wires roles different results separate body).resourcePool path)
    let rows := 2 * 2 ^ (highRemaining + lowWidth) *
      ((extra + 3) + (5 + 2 * passes extra))
    rows + (1 + (extra + 3) + Workspace.seedCost extra) ≤ total ∧
      total ≤ rows + (1 + 2 * (extra + 3) + Workspace.seedCost extra) := by
  have tail := tail_bounds p bank wires roles different results separate body path
  have lower := tail.lower
  have upper := tail.upper
  have count := prefix_classical p bank wires results separate body
    (restore p bank wires roles different) path
  have paired : WordPhase.charges extra lowWidth highRemaining =
      2 * 2 ^ (highRemaining + lowWidth) * (5 + 2 * passes extra) := by
    rw [WordPhase.charges, pow_succ, pow_add]
    ring
  rw [paired] at lower upper
  dsimp only [query]
  rw [count, Nat.mul_add _ (extra + 3)]
  omega

lemma query_gates (focus : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := Model (services := services)) (.gate focus)
      ((query p bank wires roles different results separate body).resourcePool path) ≤
      FixedLookup.gateLimit (highRemaining + lowWidth) (extra + 3) focus +
        (ResourcePool.count (model := Model (services := services)) (.gate focus)
          (body.eventCost BitWord.model services) +
          unlookupGateLimit (wordWidth := (extra + 3)) (lowWidth := lowWidth)
            (highRemaining := highRemaining) (services := services) focus) := by
  have tail := tail_bounds p bank wires roles different results separate body path
  exact gates p bank wires results separate body (restore p bank wires roles different)
    path focus (tail.nonclassical (.gate focus) (fun _ h => nomatch h))

lemma query_other (event : Resource.Event (Model (services := services)))
    (noGate : ∀ coordinate, event ≠ .gate coordinate)
    (other : ∀ coordinate, event ≠ .classicalOperation coordinate) :
    ResourcePool.count event
      ((query p bank wires roles different results separate body).resourcePool path) =
      if (.measurement (2 : ℕ+) : Resource.Event (Model (services := services))) = event then
        (extra + 3) else 0 := by
  have tail := tail_bounds p bank wires roles different results separate body path
  have zero := FixedUnlookup.restorationEnvelope_count_zero event noGate other
    (extra + 3) lowWidth highRemaining
  exact nongate p bank wires results separate body (restore p bank wires roles different)
    path event noGate other (Nat.eq_zero_of_le_zero ((tail.nonclassical event other).trans_eq zero))

lemma query_time :
    (query p bank wires roles different results separate body).quantumTime path ≤
      loadTime (highRemaining + lowWidth) p.height +
        (body.evaluatedEventDepth Resource.Event.quantumDuration +
          unlookupTime highRemaining lowWidth) := by
  have tail := tail_bounds p bank wires roles different results separate body path
  exact schedule p bank wires results separate body (restore p bank wires roles different)
    path tail.schedule

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word
