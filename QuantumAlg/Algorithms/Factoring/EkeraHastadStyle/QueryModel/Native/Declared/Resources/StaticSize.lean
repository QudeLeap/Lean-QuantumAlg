/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Placement
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Selected.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Size
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope.Resources
import all QuantumAlg.Core.Execution.Measurement.Size
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Stored syntax of the complete original one-shot compatibility execution -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution

noncomputable section

/-- The compiler chooses the normalizer or single constant-width member from public N. -/
def selectedSize (N : Nat) : Nat :=
  if 1 < N then StoredOperands.normalizedStageSize N
  else 5 + (StoredOperands.canonicalPrep N).size + (StoredOperands.canonicalReadout N).size

/-- Add the retained allocation, chronological measurements and packed result. -/
def sampleCodeSize (N : Nat) : Nat :=
  selectedSize N + 4 * measurementBits N + 10

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (parameter : CInputRef base (ParameterShape N))

private lemma originalMember_size {ctx : RuntimeCtx .quantum} {N : Nat}
    (wires : ctx.quantumWires = (Native.layout N).wires) (value : (ParameterShape N).Value) :
    (Native.declaredMember N wires value).size =
      4 + (StoredOperands.canonicalPrep N).size + (StoredOperands.canonicalReadout N).size := by
  let initial := StoredOperands.canonicalPrep N
  let query := ShortDLP.declaredCircuit AlgorithmGate.model N (Native.parameters N)
    (parameterUnit value) (parameterTarget value)
  let last := StoredOperands.canonicalReadout N
  let unit := initial.seq (query.seq last)
  have qsize : query.size = 1 := rfl
  have shape := unitaryOfEqualWires_size (Native.stageLayout N) ctx.quantumLayout
    (Native.stageContextWires N wires) unit
  have head := UnitaryCircuit.unitaryCircuit_seq_size initial (query.seq last)
  have tail := UnitaryCircuit.unitaryCircuit_seq_size query last
  have calculated := shape.trans
    (congrArg (1 + ·) (head.trans (congrArg (fun size => 1 + initial.size + size)
      (tail.trans (congrArg (fun size => 1 + size + last.size) qsize)))))
  have numeric : 1 + (1 + initial.size + (1 + 1 + last.size)) =
      4 + initial.size + last.size := by omega
  exact calculated.trans numeric

/-- Static size counts the actual selected syntax independently of any Store or path. -/
lemma declaredSelected_size :
    (selected base noQuantum N parameter).size = selectedSize N := by
  refine StoredOperands.selectedCases base noQuantum N parameter
    (fun code => code.size = selectedSize N) ?_ ?_
  · intro legal
    rw [selectedSize, ite_eq_left legal]
    exact StoredOperands.normalizedStage_size _ _
  · intro small
    rw [selectedSize, ite_eq_right small]
    let member := Native.declaredMember N (Native.nativeOracle_context_wires base noQuantum N)
      (Native.zeroParameter N)
    have size := originalMember_size (Native.nativeOracle_context_wires base noQuantum N)
      (Native.zeroParameter N)
    have numeric : 1 + (4 + (StoredOperands.canonicalPrep N).size +
        (StoredOperands.canonicalReadout N).size) =
      5 + (StoredOperands.canonicalPrep N).size + (StoredOperands.canonicalReadout N).size := by
      omega
    exact (Circuit.circuit_unitary_size (operations := BitWord.model)
      (services := .empty) member).trans ((congrArg (1 + ·) size).trans numeric)

private lemma allocation_size :
    (allocate base noQuantum N).size = 2 * measurementBits N + 3 := by
  let inputs := MeasurementCells.allocate (model := model N)
    (Native.bankContext base noQuantum N) 2 (measurementBits N)
  let context := Native.cellsContext base noQuantum N
  let result := Circuit.retain (model := model N) context context.canonicalFreshKey
    (.bits (measurementBits N)) context.canonicalFreshKey_fresh
  have inputsSize := MeasurementCells.allocate_size (model := model N)
    (Native.bankContext base noQuantum N) 2 (measurementBits N)
  have resultSize : result.size = 1 := rfl
  have numeric : 1 + (2 * measurementBits N + 1) + 1 = 2 * measurementBits N + 3 := by omega
  exact (Circuit.circuit_seq_size inputs result).trans
    ((congrArg₂ (fun left right => 1 + left + right) inputsSize resultSize).trans numeric)

private lemma body_size :
    (body base noQuantum N parameter).size = selectedSize N + 2 * measurementBits N + 4 := by
  let active := Native.context base noQuantum N
  let sample : Circuit (model N) active active :=
    Circuit.measurementSequence (readouts base noQuantum N)
  let pack : Circuit (model N) active active :=
    .classical (BitWord.application (packing base noQuantum N))
  let stage := selected base noQuantum N parameter
  have readoutCount : (readouts base noQuantum N).length = measurementBits N :=
    List.length_ofFn
  have readoutSize : sample.size = 2 * measurementBits N + 1 :=
    (Circuit.measurementSequence_size (readouts base noQuantum N)).trans
      (congrArg (fun count => 2 * count + 1) readoutCount)
  have packedSize : pack.size = 1 := rfl
  have measuredSize := (Circuit.circuit_seq_size sample pack).trans
    (congrArg₂ (fun left right => 1 + left + right) readoutSize packedSize)
  have selectedProof := declaredSelected_size base noQuantum N parameter
  have calculated := (Circuit.circuit_seq_size stage (sample.seq pack)).trans
    (congrArg₂ (fun left right => 1 + left + right) selectedProof measuredSize)
  have numeric : 1 + selectedSize N + (1 + (2 * measurementBits N + 1) + 1) =
      selectedSize N + 2 * measurementBits N + 4 := by omega
  exact calculated.trans numeric

/-- Count every constructor of the actual complete one-shot code. -/
lemma declaredSample_code_size : (code base noQuantum N parameter).size = sampleCodeSize N := by
  let initial := prepare base noQuantum N
  let setup := allocate base noQuantum N
  let measured := body base noQuantum N parameter
  have initialSize : initial.size = 1 := rfl
  have setupSize := allocation_size base noQuantum N
  have measuredSize := body_size base noQuantum N parameter
  have tail := (Circuit.circuit_seq_size setup measured).trans
    (congrArg₂ (fun left right => 1 + left + right) setupSize measuredSize)
  have complete := (Circuit.circuit_seq_size initial (setup.seq measured)).trans
    (congrArg₂ (fun left right => 1 + left + right) initialSize tail)
  have numeric : 1 + 1 + (1 + (2 * measurementBits N + 3) +
      (selectedSize N + 2 * measurementBits N + 4)) = sampleCodeSize N := by
    unfold sampleCodeSize
    omega
  exact complete.trans numeric

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
