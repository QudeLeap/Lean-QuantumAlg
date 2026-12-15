/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.Quantum
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit

/-! # Reference naturality through the actual hybrid selector

Every retained callback executes on its true chronological Store and full input
state. The native fork gates and both real subtree executions preserve the
same arbitrary external-reference action and complete original paths
[dW19, qcnotes.tex:5381,5405,5409,5420].
-/

namespace QuantumAlg.EncodedBit.WindowLookup.SelectorFrame

noncomputable section

open Execution

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel}
  {operations : ClassicalOpModel} {services : ClassicalOracleModel}

/-- Both actual subtrees and all three placed native words retain full reference covariance. -/
private lemma circuitAt_reference_natural (frame : SelectorFrame encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (callback : Fin (2 ^ width) →
      Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment)
    (callbackNatural : ∀ label, ReferenceNatural (callback label) environment)
    {remaining : Nat} (tree : SelectorTrie remaining) (depth : Nat)
    (fits : depth + remaining = width) (offset : Nat)
    (bounded : offset + 2 ^ remaining ≤ 2 ^ width) :
    ReferenceNatural
      (frame.circuitAt physical sameWires callback tree depth fits offset bounded)
      environment := by
  induction tree generalizing depth offset with
  | skip remaining =>
      intro Reference operator History _ state
      rw [circuitAt, Circuit.execute_id, Circuit.execute_id]
      exact classical_unitary _ _ _
  | leaf => exact callbackNatural _
  | @fork remaining left right leftIH rightIH =>
      dsimp only [circuitAt]
      refine (unitary_reference_natural
        (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
          (GateSpec.programList physical oracles (frame.leftGates depth (by omega))))
        environment).seq ?_
      refine (leftIH (depth + 1) (by omega) offset (left_bound bounded)).seq ?_
      refine (unitary_reference_natural
        (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
          ((frame.nextGate depth (by omega)).program physical oracles)) environment).seq ?_
      exact (rightIH (depth + 1) (by omega) (offset + 2 ^ remaining)
        (right_bound bounded)).seq
          (unitary_reference_natural
            (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
              ((frame.clearGate depth (by omega)).program physical oracles)) environment)

/-- The original full-interval selector consumes its own actual callback naturality laws. -/
private lemma circuit_reference_natural (frame : SelectorFrame encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (callback : Fin (2 ^ width) →
      Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false)
    (tree : SelectorTrie width)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment)
    (callbackNatural : ∀ label, ReferenceNatural (callback label) environment) :
    ReferenceNatural (frame.circuit physical sameWires callback tree) environment := by
  exact frame.circuitAt_reference_natural physical sameWires callback environment
    callbackNatural tree 0 (by omega) 0 (by omega)

end

end QuantumAlg.EncodedBit.WindowLookup.SelectorFrame
