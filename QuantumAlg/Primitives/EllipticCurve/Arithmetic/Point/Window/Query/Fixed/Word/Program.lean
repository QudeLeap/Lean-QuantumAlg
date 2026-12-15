/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Composition
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Scoped

/-! # The paid (extra + 3)-bit query using two disjoint lifetimes for loading and restoration -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word

open Execution ClassicalWorkspace Gate.ClassicalMask

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {extra lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (p : CycleParameters encoding ctx (extra + 3) lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wires : p.physical.toQuantum.wires = bank.layout.wires)
  (roles : ∀ i, (p.parity i).role = .workspace)
  (different : Function.Injective (fun i => (p.parity i).key))
  (results : Function.Injective (fun i => (p.output i).key))
  (separate : ∀ i, (p.output i).key ≠ p.mask.key)

def restore : Circuit (Model (services := services)) ctx ctx :=
  WordPhase.scopedRestore p.frame p.physical p.sameWires (lowTarget p bank wires)
    (ExistingBits.cells _ p.parity roles) (ExistingBits.cells_distinct _ p.parity roles different)
    (.storage p.mask.toCStorageRef) p.temporary (splitInputs p.source)

/-- The word scope starts after the measured mask is packed into the caller's store. -/
def query (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout) :
    Circuit (Model (services := services)) ctx ctx :=
  withTail p bank wires results separate (restore p bank wires roles different) body

def outcome (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (path : (query (services := services) p bank wires roles different results
      separate body).Path) : Outcome (services := services) p :=
  measurement p bank wires results separate (restore p bank wires roles different) body path

variable (onto : Function.Surjective encoding.encode)
  (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
  (environment : (Model (services := services)).Environment)

private lemma target_match (index : Fin (2 ^ lowWidth)) :
    let placed := lowTarget p bank wires
    (placed.layout.wire (placed.position index)).identity =
      (p.physical.toQuantum.wire (p.frame.lowWord.bit index).wire).identity :=
  congrArg QuantumWire.identity ((bank.wordTarget_sameTargets p.physical wires
    p.frame.lowWord p.frame.low.targetDistinct index).symm)

private def restoreLaw : Instrument (restore p bank wires roles different) Unit environment :=
  WordPhase.instrument p.frame p.physical p.sameWires (lowTarget p bank wires)
    (ExistingBits.cells _ p.parity roles) (ExistingBits.cells_distinct _ p.parity roles different)
    (.storage p.mask.toCStorageRef) p.temporary (splitInputs p.source)
    onto (target_match p bank wires) environment

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word
