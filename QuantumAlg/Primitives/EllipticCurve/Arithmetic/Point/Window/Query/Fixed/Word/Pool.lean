/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.QuantumIO
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.ClassicalLower
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Bounds

/-! # Count the complete query on each stored path, including both separated scopes -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word

open Execution ClassicalWorkspace Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {width lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (p : CycleParameters encoding ctx width lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wires : p.physical.toQuantum.wires = bank.layout.wires)
  (roles : ∀ i, (p.parity i).role = .workspace)
  (different : Function.Injective (fun i => (p.parity i).key))
  (results : Function.Injective (fun i => (p.output i).key))
  (separate : ∀ i, (p.output i).key ≠ p.mask.key)

variable (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
  (suffix : Circuit (Model (services := services)) ctx ctx)

lemma withTail_pool (path : (withTail p bank wires results separate suffix body).Path) :
    (withTail p bank wires results separate suffix body).resourcePool path =
      (scopedLoad p bank wires).resourcePool path.1 +
        (body.eventCost BitWord.model services +
          ((reset p bank wires results separate).resourcePool path.2.2.1 +
            suffix.resourcePool path.2.2.2)) := by
  obtain ⟨head, native, measured, restored⟩ := path
  change ResourcePool.ofList ((scopedLoad p bank wires).eventTrace head ++
    (body.eventTrace BitWord.model services ++
      ((reset p bank wires results separate).eventTrace measured ++ suffix.eventTrace restored)))
      = _
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append, ResourcePool.ofList_append,
    UnitaryCircuit.ofList_eventTrace_eq_eventCost body BitWord.model services]
  rfl

variable (path : (withTail p bank wires results separate suffix body).Path)

attribute [local irreducible] Circuit.resourcePool ResourcePool.weightedCount

lemma prefix_classical :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((withTail p bank wires results separate suffix body).resourcePool path) =
        2 * 2 ^ (highRemaining + lowWidth) * width +
          (1 + ResourcePool.weightedCount Resource.Event.classicalOperationWeight
            (suffix.resourcePool path.2.2.2)) := by
  let target := p.frame.cycleTarget p.lookup p.outsideAddress p.outsideStack
  let placed := resultTarget p bank wires
  have upper := FixedLookup.scopedCode_classicalCost_le (oracles := .empty) (services := services)
    p.source p.lookup target p.physical p.sameWires placed p.height path.1
  have lower := FixedLookup.copyCount_le_scopedCode_classicalCost (oracles := .empty)
    (services := services) p.source p.lookup target p.physical p.sameWires placed p.height path.1
  have copies := le_antisymm upper lower
  have pack := (readout p results separate).directReset_classical_weight
    (services := services) placed p.physical p.sameWires
    p.frame.result p.frame.resultDistinct path.2.2.1
  rw [withTail_pool, ResourcePool.weightedCount_add, ResourcePool.weightedCount_add,
    ResourcePool.weightedCount_add, RuntimeTable.Insertion.native_classical_weight, Nat.zero_add]
  exact congrArg₂ (· + ·) copies (congrArg₂ (· + ·) pack rfl)

lemma gates (focus : AlgorithmGate.Coordinate)
    (budget : ResourcePool.count (model := Model (services := services)) (.gate focus)
        (suffix.resourcePool path.2.2.2) ≤
      ResourcePool.count (model := Model (services := services)) (.gate focus)
        (RuntimeUnlookup.restorationEnvelope services width lowWidth highRemaining)) :
    ResourcePool.count (model := Model (services := services)) (.gate focus)
      ((withTail p bank wires results separate suffix body).resourcePool path) ≤
      FixedLookup.gateLimit (highRemaining + lowWidth) width focus +
        (ResourcePool.count (model := Model (services := services)) (.gate focus)
          (body.eventCost BitWord.model services) +
        ((if AlgorithmGate.Coordinate.singleQubit = focus then 2 * width else 0) +
          ResourcePool.count (model := Model (services := services)) (.gate focus)
          (RuntimeUnlookup.restorationEnvelope services width lowWidth highRemaining))) := by
  let target := p.frame.cycleTarget p.lookup p.outsideAddress p.outsideStack
  let placed := resultTarget p bank wires
  have load := FixedLookup.scopedCode_gateCount_le (oracles := .empty) (services := services)
    p.source p.lookup target p.physical p.sameWires placed p.height focus path.1
  have packed := (readout p results separate).directReset_gate_count_le
    (oracles := .empty) (services := services) placed p.physical p.sameWires
    p.frame.result p.frame.resultDistinct focus path.2.2.1
  rw [withTail_pool, ResourcePool.count_add, ResourcePool.count_add, ResourcePool.count_add]
  exact Nat.add_le_add load (Nat.add_le_add le_rfl (Nat.add_le_add packed budget))

open EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage

lemma nongate (event : Resource.Event (Model (services := services)))
    (noGate : ∀ coordinate, event ≠ .gate coordinate)
    (other : ∀ coordinate, event ≠ .classicalOperation coordinate)
    (zero : ResourcePool.count event (suffix.resourcePool path.2.2.2) = 0) :
    ResourcePool.count event
      ((withTail p bank wires results separate suffix body).resourcePool path) =
      if (.measurement (2 : ℕ+) : Resource.Event (Model (services := services))) = event then
        width else 0 := by
  let target := p.frame.cycleTarget p.lookup p.outsideAddress p.outsideStack
  let placed := resultTarget p bank wires
  have loading := FixedLookup.scopedCode_other_count p.source p.lookup target p.physical
    p.sameWires placed p.height event noGate other path.1
  have native : ResourcePool.count event (body.eventCost BitWord.model services) = 0 := by
    rw [UnitaryCircuit.unitaryCircuit_event_count_classical_context]
    cases event with
    | gate coordinate => exact (noGate coordinate rfl).elim
    | oracle impossible => exact nomatch impossible
    | classicalOperation _ | classicalQuery _ | preparation _ | measurement _ => rfl
  have packed := ResultFrame.directReset_other_count event noGate other
    (readout p results separate) placed p.physical p.sameWires p.frame.result
    p.frame.resultDistinct path.2.2.1
  rw [withTail_pool, ResourcePool.count_add, ResourcePool.count_add, ResourcePool.count_add,
    native, Nat.zero_add, zero, Nat.add_zero]
  exact (congrArg₂ (· + ·) loading packed).trans (Nat.zero_add _)

lemma schedule
    (limit : suffix.quantumTime path.2.2.2 ≤
      2 * (2 ^ lowWidth + lowWidth) + ((2 * lowWidth + 8) * 2 ^ (highRemaining + 1) - 8)) :
    (withTail p bank wires results separate suffix body).quantumTime path ≤
      loadTime (highRemaining + lowWidth) p.height +
        (body.evaluatedEventDepth Resource.Event.quantumDuration +
          unlookupTime highRemaining lowWidth) := by
  have load := FixedLookup.scopedCode_quantumTime_le (oracles := .empty)
    (services := services) p.source p.lookup
    (p.frame.cycleTarget p.lookup p.outsideAddress p.outsideStack)
    p.physical p.sameWires (resultTarget p bank wires) p.height path.1
  have packed := (readout p results separate).directReset_quantumTime_le
    (oracles := .empty) (services := services) (resultTarget p bank wires)
    p.physical p.sameWires p.frame.result p.frame.resultDistinct path.2.2.1
  unfold withTail at path ⊢
  rcases path with ⟨head, native, measured, restored⟩
  rw [Circuit.quantumTime_seq, Circuit.quantumTime_seq, Circuit.quantumTime_seq,
    Circuit.quantumTime_embed, Circuit.quantumTime_embed]
  refine Nat.add_le_add load (Nat.add_le_add ?_ (Nat.add_le_add packed limit))
  exact (UnitaryCircuit.unitaryCircuit_quantumDuration_classical_context body BitWord.model
    services).le

lemma reuse (budget : SpacePool .quantum)
    (copies : ((copyShapes width).map (SpacePool.ofShape (kind := .quantum))).sum ≤ budget)
    (final : suffix.peakResidentSpace path.2.2.2 ≤ budget + ctx.residentSpace) :
    (withTail p bank wires results separate suffix body).peakResidentSpace path ≤
      budget + ctx.residentSpace := by
  have load := FixedLookup.scopedCode_peakResidentSpace_le (oracles := .empty)
    (services := services) p.source p.lookup
    (p.frame.cycleTarget p.lookup p.outsideAddress p.outsideStack)
    p.physical p.sameWires (resultTarget p bank wires) p.height path.1
  have kept : ctx.residentSpace ≤ budget + ctx.residentSpace := fun _ => Nat.le_add_left _ _
  unfold withTail at path ⊢
  rw [Circuit.peakResidentSpace_seq, Circuit.peakResidentSpace_seq, Circuit.peakResidentSpace_seq,
    Circuit.peakResidentSpace_embed, Circuit.peakResidentSpace_embed]
  exact SpacePool.max_le (load.trans (add_le_add copies le_rfl))
    (SpacePool.max_le kept (SpacePool.max_le kept final))

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word
