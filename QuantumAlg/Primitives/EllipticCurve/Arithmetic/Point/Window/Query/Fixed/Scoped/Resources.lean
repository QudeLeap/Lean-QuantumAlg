/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Time
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Gates
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Classical
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Insertion.ClassicalWeight
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Space

/-! # Account for the literal query scopes and the original arithmetic placement -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution Execution.ClassicalWorkspace Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {wordWidth lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wholeBank : parameters.physical.toQuantum.wires = bank.layout.wires)
  (parityRoles : ∀ index, (parameters.parity index).role = .workspace)
  (parityDistinct : Function.Injective (fun index => (parameters.parity index).key))
  (outputDistinct : Function.Injective (fun index => (parameters.output index).key))
  (outputSeparate : ∀ index, (parameters.output index).key ≠ parameters.mask.key)
  (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)

/-- Count the complete syntax, including every copied bit's scope and both physical embeddings. -/
lemma scoped_size_le :
    (scopedCircuit (services := services) parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate body).size ≤
      wordWidth + 3 + fixedPartSize wordWidth lowWidth highRemaining parameters.height + body.size
        := by
  have rest := restore_size_le (services := services) parameters bank wholeBank parityRoles
    parityDistinct
  have measured := (readout parameters outputDistinct outputSeparate).directReset_size
    (oracles := .empty) (services := services) (resultTarget parameters bank wholeBank)
    parameters.physical parameters.sameWires parameters.frame.result parameters.frame.resultDistinct
  unfold scopedCircuit scopedLoad unlookup fixedPartSize
  rw [Circuit.circuit_seq_size, Circuit.circuit_seq_size, Circuit.circuit_embed_size,
    Circuit.circuit_embed_size, Circuit.circuit_seq_size, Circuit.circuit_unitary_size,
    FixedLookup.scopedCode_size, measured]
  omega

/-- Sequential lexical reuse preserves the same actual native quantum-depth ceiling. -/
lemma scoped_quantumTime_le
    (path : (scopedCircuit (services := services) parameters bank wholeBank parityRoles
      parityDistinct
      outputDistinct outputSeparate body).Path) :
    (scopedCircuit (services := services) parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate body).quantumTime path ≤
        loadTime (highRemaining + lowWidth) parameters.height +
          (body.evaluatedEventDepth Resource.Event.quantumDuration +
            unlookupTime highRemaining lowWidth) := by
  have loading := FixedLookup.scopedCode_quantumTime_le (oracles := .empty) (services := services)
    parameters.source parameters.lookup
    (parameters.frame.cycleTarget parameters.lookup parameters.outsideAddress
      parameters.outsideStack)
    parameters.physical parameters.sameWires (resultTarget parameters bank wholeBank)
    parameters.height path.1
  have finished := unlookup_quantumTime_le (services := services) parameters bank wholeBank
    parityRoles parityDistinct outputDistinct outputSeparate path.2.2
  unfold scopedCircuit at path ⊢
  rcases path with ⟨head, native, tail⟩
  rw [Circuit.quantumTime_seq, Circuit.quantumTime_seq,
    Circuit.quantumTime_embed, Circuit.quantumTime_embed]
  change (scopedLoad (services := services) parameters bank wholeBank).quantumTime head +
    (DepthExpr.depthEval Resource.Event.quantumDuration (body.eventDepth BitWord.model services) +
      (unlookup parameters bank wholeBank parityRoles parityDistinct outputDistinct
        outputSeparate).quantumTime
        tail) ≤ _
  rw [UnitaryCircuit.unitaryCircuit_quantumDuration_classical_context]
  exact Nat.add_le_add loading (Nat.add_le_add le_rfl finished)

/-- Only the actual copy cells increase the resident peak during one complete query. -/
lemma scoped_peakResidentSpace_le
    (path : (scopedCircuit (services := services) parameters bank wholeBank parityRoles
      parityDistinct
      outputDistinct outputSeparate body).Path) :
    (scopedCircuit (services := services) parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate body).peakResidentSpace path ≤
        ((copyShapes wordWidth).map (SpacePool.ofShape (kind := .quantum))).sum +
          ctx.residentSpace := by
  have loading := FixedLookup.scopedCode_peakResidentSpace_le (oracles := .empty)
    (services := services) parameters.source parameters.lookup
    (parameters.frame.cycleTarget parameters.lookup parameters.outsideAddress
      parameters.outsideStack)
    parameters.physical parameters.sameWires (resultTarget parameters bank wholeBank)
    parameters.height path.1
  have retained : ctx.residentSpace ≤
      ((copyShapes wordWidth).map (SpacePool.ofShape (kind :=
        .quantum))).sum + ctx.residentSpace := by
    apply SpacePool.le_iff_count.mpr
    intro coordinate
    rw [SpacePool.count_add]
    exact Nat.le_add_left _ _
  unfold scopedCircuit at path ⊢
  rcases path with ⟨head, native, tail⟩
  rw [Circuit.peakResidentSpace_seq, Circuit.peakResidentSpace_seq,
    Circuit.peakResidentSpace_embed, Circuit.peakResidentSpace_embed]
  exact SpacePool.max_le loading (SpacePool.max_le retained retained)

private lemma scoped_resourcePool
    (path : (scopedCircuit (services := services) parameters bank wholeBank parityRoles
      parityDistinct
      outputDistinct outputSeparate body).Path) :
    (scopedCircuit (services := services) parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate body).resourcePool path =
        (scopedLoad parameters bank wholeBank).resourcePool path.1 +
          (body.eventCost BitWord.model services +
            (unlookup parameters bank wholeBank parityRoles parityDistinct
              outputDistinct outputSeparate).resourcePool path.2.2) := by
  rcases path with ⟨head, native, tail⟩
  change ResourcePool.ofList ((scopedLoad parameters bank wholeBank).eventTrace head ++
    (body.eventTrace BitWord.model services ++
      (unlookup parameters bank wholeBank parityRoles parityDistinct
        outputDistinct outputSeparate).eventTrace tail)) = _
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append,
    UnitaryCircuit.ofList_eventTrace_eq_eventCost body BitWord.model services]
  rfl

/-- Both physical placements keep the three native gate coordinates of the strict child's bound. -/
lemma scoped_gateCount_le (focus : AlgorithmGate.Coordinate)
    (path : (scopedCircuit (services := services) parameters bank wholeBank parityRoles
      parityDistinct
      outputDistinct outputSeparate body).Path) :
    ResourcePool.count (model := Model (services := services)) (.gate focus)
      ((scopedCircuit parameters bank wholeBank parityRoles parityDistinct outputDistinct
        outputSeparate
        body).resourcePool path) ≤
        FixedLookup.gateLimit (highRemaining + lowWidth) wordWidth focus +
          (ResourcePool.count (model := Model (services := services)) (.gate focus)
            (body.eventCost BitWord.model services) +
            unlookupGateLimit (wordWidth := wordWidth) (lowWidth := lowWidth)
              (highRemaining := highRemaining) (services := services) focus) := by
  have loading := FixedLookup.scopedCode_gateCount_le (oracles := .empty) (services := services)
    parameters.source parameters.lookup
    (parameters.frame.cycleTarget parameters.lookup parameters.outsideAddress
      parameters.outsideStack)
    parameters.physical parameters.sameWires (resultTarget parameters bank wholeBank)
    parameters.height focus path.1
  have finished := unlookup_gateCount_le parameters bank wholeBank parityRoles parityDistinct
    outputDistinct outputSeparate focus path.2.2
  rw [scoped_resourcePool, ResourcePool.count_add, ResourcePool.count_add]
  exact Nat.add_le_add loading (Nat.add_le_add le_rfl finished)

/-- Every lookup copy, pack and original paid parity row contributes to the actual classical
count. -/
lemma scoped_classicalOperations_le
    (path : (scopedCircuit (services := services) parameters bank wholeBank parityRoles
      parityDistinct
      outputDistinct outputSeparate body).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((scopedCircuit parameters bank wholeBank parityRoles parityDistinct outputDistinct
        outputSeparate
        body).resourcePool path) ≤
        2 * 2 ^ (highRemaining + lowWidth) * wordWidth +
          (1 + 2 ^ (highRemaining + 1) * 2 ^ lowWidth * (2 * wordWidth + 1)) := by
  have loading := FixedLookup.scopedCode_classicalCost_le (oracles := .empty) (services := services)
    parameters.source parameters.lookup
    (parameters.frame.cycleTarget parameters.lookup parameters.outsideAddress
      parameters.outsideStack)
    parameters.physical parameters.sameWires (resultTarget parameters bank wholeBank)
    parameters.height path.1
  have finished := unlookup_classical_le parameters bank wholeBank parityRoles parityDistinct
    outputDistinct outputSeparate path.2.2
  rw [scoped_resourcePool, ResourcePool.weightedCount_add, ResourcePool.weightedCount_add,
    RuntimeTable.Insertion.native_classical_weight, Nat.zero_add]
  exact Nat.add_le_add loading finished

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
