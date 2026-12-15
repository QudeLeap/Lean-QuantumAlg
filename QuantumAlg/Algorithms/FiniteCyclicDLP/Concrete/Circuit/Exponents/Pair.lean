/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Core.Base.Tensor.Basic
import all QuantumAlg.Core.Base.Tensor.Certified
import all QuantumAlg.Core.Base.UnitaryCircuit
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Prefix.Matrix
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Suffix
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Suffix.Matrix
import all QuantumAlg.Core.Base.UnitaryCircuit.Physical
import all QuantumAlg.Core.Base.UnitaryCircuit.Sequence

/-! # Identical native words on disjoint consecutive qubit blocks -/

namespace QuantumAlg.FiniteCyclicDLP.ConcreteCircuitAccess

noncomputable section

private lemma consecutiveSelections_disjoint (n : Nat) :
    Disjoint (UnitaryCircuit.binaryPrefixEmbedding n n).selection
      (UnitaryCircuit.binarySuffixEmbedding n n).selection := by
  classical
  apply Finset.disjoint_left.mpr
  intro index inLeft inRight
  obtain ⟨left, _, leftEq⟩ := Finset.mem_map.mp inLeft
  obtain ⟨right, _, rightEq⟩ := Finset.mem_map.mp inRight
  have leftValue := congrArg Fin.val leftEq
  have rightValue := congrArg Fin.val rightEq
  change left.val = index.val at leftValue
  change n + right.val = index.val at rightValue
  have leftBound : left.val < n := left.isLt
  omega

/-- Execute two identical native words on disjoint consecutive qubit blocks.
The result type fixes every physical identity and dimension. -/
def pairConsecutiveCircuit {gates : GateModel} {oracles : OracleModel} {n : Nat}
    (body : UnitaryCircuit gates oracles
      (QuantumSignature.qubits n).canonicalPlacement.layout) :
    UnitaryCircuit gates oracles
      (QuantumSignature.qubits (n + n)).canonicalPlacement.layout :=
  UnitaryCircuit.parallel body (body.relabel (UnitaryCircuit.binarySuffixShift n))
    (UnitaryCircuit.binaryPrefixEmbedding n n)
    (UnitaryCircuit.binarySuffixEmbedding n n) (consecutiveSelections_disjoint n)

/-- Both copies retain their actual native event sequences. -/
@[simp] lemma pairConsecutiveCircuit_eventTrace
    {gates : GateModel} {oracles : OracleModel} {n : Nat}
    (body : UnitaryCircuit gates oracles
      (QuantumSignature.qubits n).canonicalPlacement.layout) :
    (pairConsecutiveCircuit body).eventTrace = body.eventTrace ++ body.eventTrace := by
  change body.eventTrace ++
    (body.relabel (UnitaryCircuit.binarySuffixShift n)).eventTrace = _
  rw [UnitaryCircuit.relabel_eventTrace]

/-- Parallel placement adds the native event pools of both actual words. -/
@[simp] lemma pairConsecutiveCircuit_eventCost
    {gates : GateModel} {oracles : OracleModel} {n : Nat}
    (body : UnitaryCircuit gates oracles
      (QuantumSignature.qubits n).canonicalPlacement.layout) :
    (pairConsecutiveCircuit body).eventCost = body.eventCost + body.eventCost := by
  rw [pairConsecutiveCircuit, UnitaryCircuit.parallel_eventCost,
    UnitaryCircuit.relabel_eventCost]

/-- The physically disjoint words retain a parallel dependency boundary. -/
@[simp] lemma pairConsecutiveCircuit_eventDepth
    {gates : GateModel} {oracles : OracleModel} {n : Nat}
    (body : UnitaryCircuit gates oracles
      (QuantumSignature.qubits n).canonicalPlacement.layout) :
    (pairConsecutiveCircuit body).eventDepth =
      .tensor body.eventDepth body.eventDepth := by
  change DepthExpr.tensor body.eventDepth
    (body.relabel (UnitaryCircuit.binarySuffixShift n)).eventDepth = _
  rw [UnitaryCircuit.relabel_eventDepth]

/-- Two identical parallel words have one branch's depth for every duration assignment. -/
@[simp] lemma pairConsecutiveCircuit_evaluatedEventDepth
    {gates : GateModel} {oracles : OracleModel} {n : Nat}
    (body : UnitaryCircuit gates oracles
      (QuantumSignature.qubits n).canonicalPlacement.layout)
    (duration : Resource.Event (.quantum gates oracles) → Nat) :
    (pairConsecutiveCircuit body).evaluatedEventDepth duration =
      body.evaluatedEventDepth duration := by
  rw [pairConsecutiveCircuit, UnitaryCircuit.evaluatedEventDepth_parallel,
    UnitaryCircuit.relabel_evaluatedEventDepth, Nat.max_self]

/-- The paired native word is exactly the tensor of the original operators,
including their phases and action away from the prepared zero input. -/
lemma pairConsecutiveCircuit_binaryMatrix
    {gates : GateModel} {oracles : OracleModel}
    {environment : oracles.Interpretation} {n : Nat}
    (body : UnitaryCircuit gates oracles
      (QuantumSignature.qubits n).canonicalPlacement.layout) :
    ((pairConsecutiveCircuit body).binaryMatrix environment) = (body.binaryMatrix
      environment).tensor (body.binaryMatrix environment) := by
  have sameMatrix : ((pairConsecutiveCircuit body).binaryMatrix environment) =
      (((body.onBinaryPrefix n).seq (body.onBinarySuffix n)).binaryMatrix environment) := rfl
  rw [sameMatrix, UnitaryCircuit.unitaryCircuit_binaryMatrix_seq,
    UnitaryCircuit.unitaryCircuit_onBinaryPrefix_binaryMatrix,
    UnitaryCircuit.unitaryCircuit_onBinarySuffix_binaryMatrix]
  apply Subtype.ext
  change HilbertOperator.tensor 1 ((body.binaryMatrix environment) : HilbertOperator (Qubits n)) *
      HilbertOperator.tensor ((body.binaryMatrix environment) : HilbertOperator (Qubits n)) 1 =
    HilbertOperator.tensor ((body.binaryMatrix environment) : HilbertOperator (Qubits n))
      ((body.binaryMatrix environment) : HilbertOperator (Qubits n))
  rw [HilbertOperator.tensor_mul_tensor, one_mul, mul_one]

end

end QuantumAlg.FiniteCyclicDLP.ConcreteCircuitAccess
