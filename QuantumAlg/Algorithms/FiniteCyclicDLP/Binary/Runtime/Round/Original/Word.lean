/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.View.Operator
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.View.Source
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Circuit
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Concrete.Circuit.Exponents
import all QuantumAlg.Core.Base.UnitaryCircuit.Layout
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Execution
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.NativeModel

/-! # The real parallel source and inverse Fourier words have the original full matrices -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution UnitaryCircuit

noncomputable section

private def castPlacement {inner outer : Nat} {localLayout : QuantumLayout inner}
    {before after : QuantumLayout outer} (same : before = after)
    (placement : QuantumLayout.Embedding localLayout before) :
    QuantumLayout.Embedding localLayout after := same ▸ placement

private lemma castPlacement_position {inner outer : Nat} {localLayout : QuantumLayout inner}
    {before after : QuantumLayout outer} (same : before = after)
    (placement : QuantumLayout.Embedding localLayout before) :
    (castPlacement same placement).position = placement.position := by
  subst after
  rfl

private lemma placement_eq_of_positions {inner outer : Nat} {localLayout : QuantumLayout inner}
    {layout : QuantumLayout outer} {first second : QuantumLayout.Embedding localLayout layout}
    (same : first.position = second.position) : first = second := by
  cases first
  cases second
  cases same
  rfl

private lemma cast_tensor_operator {gates : GateModel} {oracles : OracleModel}
    {leftWidth rightWidth : Nat} {leftLayout : QuantumLayout leftWidth}
    {rightLayout : QuantumLayout rightWidth} {target : QuantumLayout (leftWidth + rightWidth)}
    (left : UnitaryCircuit gates oracles leftLayout)
    (right : UnitaryCircuit gates oracles rightLayout)
    (apart : List.Disjoint leftLayout.identities rightLayout.identities)
    (same : QuantumLayout.append leftLayout rightLayout apart = target)
    (environment : oracles.Interpretation) :
    ((left.tensor right apart).castLayout same).matrix environment =
      (castPlacement same
        (QuantumLayout.appendRightEmbedding leftLayout rightLayout apart)).liftOperator
          (right.matrix environment) *
      (castPlacement same
        (QuantumLayout.appendLeftEmbedding leftLayout rightLayout apart)).liftOperator
          (left.matrix environment) := by
  subst target
  exact UnitaryCircuit.tensor_embedded_matrix left right apart environment

universe u

variable {G : Type u} [Group G] (source : KnownOrderProblem G)

local notation "t" => OrderPreparation.width source

private lemma phaseWord_source_pair
    (word : UnitaryCircuit AlgorithmGate.model (Binary.Oracle.model source)
      (OrderPreparation.layout source))
    (environment : (Binary.Oracle.model source).Interpretation) :
    (ConcreteCircuitAccess.pairConsecutiveCircuit word).matrix environment =
      (Binary.Circuit.pairCircuit source word
        (word.relabel (Binary.Circuit.secondShift source))).matrix environment := by
  let left := OrderPreparation.layout source
  let right := Binary.Circuit.secondLayout source
  let apart := Binary.Circuit.binaryCircuit_exponentLayouts_disjoint source
  let same := Binary.Circuit.binaryCircuit_pairLayout_eq_exponentLayout source
  let first := castPlacement same (QuantumLayout.appendLeftEmbedding left right apart)
  let second := castPlacement same (QuantumLayout.appendRightEmbedding left right apart)
  have leftPlace : first = UnitaryCircuit.binaryPrefixEmbedding t t := by
    apply placement_eq_of_positions
    exact (castPlacement_position same _).trans (Function.Embedding.ext fun _ => rfl)
  have rightPlace : second = UnitaryCircuit.binarySuffixEmbedding t t := by
    apply placement_eq_of_positions
    exact (castPlacement_position same _).trans (Function.Embedding.ext fun _ => rfl)
  have original := cast_tensor_operator word (word.relabel (Binary.Circuit.secondShift source))
    apart same environment
  change (Binary.Circuit.pairCircuit source word
    (word.relabel (Binary.Circuit.secondShift source))).matrix environment =
      second.liftOperator ((word.relabel (Binary.Circuit.secondShift source)).matrix environment) *
      first.liftOperator (word.matrix environment) at original
  rw [original, leftPlace, rightPlace]
  exact UnitaryCircuit.parallel_matrix_raw (environment := environment) word
    (word.relabel (UnitaryCircuit.binarySuffixShift t)) _ _ _

private lemma phaseWorkspaceWord_source
    (word : UnitaryCircuit AlgorithmGate.model (Binary.Oracle.model source)
      (OrderPreparation.layout source)) :
    (phaseWorkspaceWord (Geometry.ofProblem source)
      (ConcreteCircuitAccess.pairConsecutiveCircuit word)).matrix
        (Binary.Oracle.interpretation source) =
      (Binary.Circuit.withWorkspace source (Binary.Circuit.pairCircuit source word
        (word.relabel (Binary.Circuit.secondShift source)))).matrix
          (Binary.Oracle.interpretation source) := by
  let geom := Geometry.ofProblem source
  let env := Binary.Oracle.interpretation source
  let spectator := UnitaryCircuit.identity AlgorithmGate.model (Binary.Oracle.model source)
    geom.workspaceLayout
  let left := ConcreteCircuitAccess.pairConsecutiveCircuit word
  let right := Binary.Circuit.pairCircuit source word
    (word.relabel (Binary.Circuit.secondShift source))
  let keep := QuantumLayout.appendRightEmbedding geom.exponentLayout geom.workspaceLayout
    geom.layout_disjoint
  let place := QuantumLayout.appendLeftEmbedding geom.exponentLayout geom.workspaceLayout
    geom.layout_disjoint
  have first := UnitaryCircuit.tensor_embedded_matrix left spectator geom.layout_disjoint env
  have second := UnitaryCircuit.tensor_embedded_matrix right spectator geom.layout_disjoint env
  have combined := congrArg (fun op => keep.liftOperator (spectator.matrix env) *
    place.liftOperator op) (phaseWord_source_pair source word env)
  exact first.trans (combined.trans second.symm)

/-- The same D2 paid source word agrees with the original native preparation for this order. -/
lemma paidSourceWord_original
    (fits : (Geometry.ofProblem source).orderWidth + 1 ≤ (Geometry.ofProblem source).phaseWidth)
    (within : source.order < 2 ^ ((Geometry.ofProblem source).orderWidth + 1)) :
    (phaseWorkspaceWord (Geometry.ofProblem source)
      (paidSourceWord (Geometry.ofProblem source) source.order_pos within fits)).matrix
        (Binary.Oracle.interpretation source) =
      (Binary.Circuit.preparations source (OrderExecution.canonicalExpansion source)).matrix
        (Binary.Oracle.interpretation source) :=
  phaseWorkspaceWord_source source (OrderPreparation.Native.circuit (Binary.Oracle.model source)
    source (OrderExecution.canonicalExpansion source))

/-- The actual inverse Fourier pair has the same complete operator as the original runtime. -/
lemma inverseFourierWord_original :
    (inverseFourierWord (Geometry.ofProblem source)).matrix (Binary.Oracle.interpretation source) =
      (Binary.Circuit.inverseQFTs source).matrix (Binary.Oracle.interpretation source) := by
  exact (AlgorithmGate.Ratio.includeWord_matrix
    (numeratorWidth := 1) (denominatorWidth := (Geometry.ofProblem source).orderWidth + 1)
    (inverseFourierOriginal (Geometry.ofProblem source))
    (Binary.Oracle.interpretation source)).trans
      (phaseWorkspaceWord_source source
        (QuantumFourierTransform.Native.inverseCircuit (Binary.Oracle.model source) t))

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
