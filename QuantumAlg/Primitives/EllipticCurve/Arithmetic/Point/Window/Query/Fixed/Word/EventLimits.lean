/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Pool
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.EventLimits
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Allowance

/-! # Native nongate inventory of one real measured word-parity query -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word

open Execution ClassicalWorkspace Gate.ClassicalMask

noncomputable section

attribute [local irreducible] Circuit.resourcePool

open QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {width lowWidth highRemaining : Nat}
  (p : CycleParameters encoding ctx width lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wires : p.physical.toQuantum.wires = bank.layout.wires)
  (results : Function.Injective (fun i => (p.output i).key))
  (separate : ∀ i, (p.output i).key ≠ p.mask.key)

private lemma withTail_nonGate (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (suffix : Circuit (Model (services := .empty)) ctx ctx)
    (path : (withTail p bank wires results separate suffix body).Path)
    (budget : ResourcePool (Model (services := .empty)))
    (tail : suffix.resourcePool path.2.2.2 ≤ budget) :
    AlgorithmGate.nonGateEnvelope
      ((withTail p bank wires results separate suffix body).resourcePool path) ≤
      AlgorithmGate.nonGateEnvelope
        (FixedLookup.scopedCopyEnvelope (highRemaining + lowWidth) width +
          (measuredResetWordEnvelope .empty width + budget)) := by
  have load := FixedLookup.scopedCode_nonGatePool_le p.source p.lookup
    (p.frame.cycleTarget p.lookup p.outsideAddress p.outsideStack)
    p.physical p.sameWires (resultTarget p bank wires) p.height path.1
  have measured := (readout p results separate).directReset_pool_le (services := .empty)
    (resultTarget p bank wires) p.physical p.sameWires p.frame.result p.frame.resultDistinct
    path.2.2.1
  rw [withTail_pool]
  exact combineQuery _ _ _ _ _ load (AlgorithmGate.nonGateEnvelope_unitary body)
    (add_le_add measured tail)

end

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {extra lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (p : CycleParameters encoding ctx (extra + 3) lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wires : p.physical.toQuantum.wires = bank.layout.wires)
  (roles : ∀ i, (p.parity i).role = .workspace)
  (different : Function.Injective (fun i => (p.parity i).key))
  (results : Function.Injective (fun i => (p.output i).key))
  (separate : ∀ i, (p.output i).key ≠ p.mask.key)

def queryEventBudget (extra lowWidth highRemaining : Nat) :
    ResourcePool (Model (services := .empty)) :=
  FixedLookup.scopedCopyEnvelope (highRemaining + lowWidth) (extra + 3) +
    (measuredResetWordEnvelope .empty (extra + 3) +
      WordPhase.scopePool extra .empty lowWidth highRemaining)

lemma query_nonGatePool_le (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (path : (query (services := .empty) p bank wires roles different results separate body).Path) :
    AlgorithmGate.nonGateEnvelope
      ((query p bank wires roles different results separate body).resourcePool path) ≤
      AlgorithmGate.nonGateEnvelope (queryEventBudget extra lowWidth highRemaining) := by
  have tail := WordPhase.scope_pool_le (services := .empty) p.frame p.physical p.sameWires
    (lowTarget p bank wires) (ExistingBits.cells _ p.parity roles)
    (ExistingBits.cells_distinct _ p.parity roles different)
    (.storage p.mask.toCStorageRef) p.temporary (splitInputs p.source) path.2.2.2
  exact withTail_nonGate p bank wires results separate body
    (restore p bank wires roles different) path _ tail

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word
