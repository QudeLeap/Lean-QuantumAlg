/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Row.Program
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Execution
import all QuantumAlg.Components.Classical.Modular.NativePower.ScopedLaws
import all QuantumAlg.Components.Classical.ConstantWord.Semantics
import all QuantumAlg.Core.Execution.Instrument.Sequence

/-!
# Complete actual preparation and measured row records

The loader and aliased multiplier retain their real intermediate Store and
chronological paths. The existing Capacity instrument reads that returned
Store. Its original outcomes, full Reference and incoming History pass
through the real lexical weight allocation and release.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Row

noncomputable section

open Execution Execution.Instrument ClassicalRoutines ClassicalRoutines.Modular
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- The proved classical execution supplies identity Kraus rows with its complete actual path. -/
private def deterministic
    (code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment)
    (step : Store ctx → Store ctx × code.Path)
    (equation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      code.execute environment Reference state = state.mapClassical (fun original =>
        let next := step original.1
        (next.1, (original.2.1, (original.2.2, next.2))))) :
    RecordedInstrument code Unit environment where
  record original _ := let next := step original.1; ((next.1, original.2), next.2)
  operator _ _ := 1
  blocks := by
    intro Reference History _ state result
    rw [equation, ExecutionState.mapClassical_block_matrix]
    have identity : referenceLift (Local := ctx.register) Reference 1 = 1 := by
      ext ⟨first, reference⟩ ⟨second, other⟩
      by_cases localSame : first = second <;> by_cases referenceSame : reference = other <;>
        simp [referenceLift, Matrix.one_apply, localSame, referenceSame]
    simp only [Fintype.sum_unique, identity, Matrix.conjTranspose_one, one_mul, mul_one]
    apply Finset.sum_congr rfl
    intro original _
    exact ite_decisions _ _ _ _

/-- The actual loader result feeds the aliased multiplier with both chronological paths. -/
def preparationStep (selector : Fin width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (weight : CWriteRef ctx (.unsignedWord width)) :
    Store ctx → Store ctx × (preparation (oracles := oracles) (services := services)
      selector coefficient modulus weight).Path :=
  Circuit.sequenceStoreRecord
    (ConstantWord.circuit (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      weight (2 ^ selector.val))
    (NativePower.scopedMultiply coefficient (NativePower.wordRead weight) modulus weight)
    (ConstantWord.foldStep
      (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      weight (List.ofFn (ConstantWord.constantBits width (2 ^ selector.val))))
    (NativePower.scopedMultiplyStep
      (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      coefficient (NativePower.wordRead weight) modulus weight)

/-- The real paid preparation preserves every correlated reference block and service state. -/
lemma row_preparation_execute (selector : Fin width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (weight : CWriteRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (preparation selector coefficient modulus weight).execute environment Reference state =
      state.mapClassical (fun original =>
        let next := preparationStep (oracles := oracles) (services := services)
          selector coefficient modulus weight original.1
        (next.1, (original.2.1, (original.2.2, next.2)))) := by
  exact Circuit.execute_sequenceStoreRecord _ _ environment _ _
    (fun reference _ _ input => ConstantWord.constantWord_fold_execute _ _ reference input)
    (fun reference _ _ input => NativePower.nativePower_scopedMultiply_execute _ _ _ _
      reference input) Reference state

/-- The returned preparation Store feeds the same Capacity instrument and measured outcome. -/
def actualBody {Data : Type} {encoding : BinaryLabelEncoding Data}
    (selector : Fin width) (layout :
      Capacity.Frame encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (weight : CWriteRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    RecordedInstrument.Packed
      ((preparation selector coefficient modulus weight).seq
        (Capacity.program
          physical sameWires layout modulus (NativePower.wordRead weight))) environment := by
  let tail := Capacity.actual
    physical sameWires environment layout modulus (NativePower.wordRead weight)
  letI : Fintype tail.1 := tail.2.1
  exact RecordedInstrument.pack
    ((deterministic (preparation selector coefficient modulus weight) environment
      (preparationStep selector coefficient modulus weight)
      (row_preparation_execute selector coefficient modulus weight environment)).seq tail.2.2)

/-- The real workspace push and pop retain the same preparation and measured row records. -/
def actual (layout : Measured.Layout encoding width)
    (selector : Fin width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    RecordedInstrument.Packed (program layout selector physical sameWires coefficient modulus)
      environment :=
  packedWorkspace ctx.canonicalFreshKey (.unsignedWord width) ctx.canonicalFreshKey_fresh
    (actualBody (ctx := weightCtx ctx width) selector (frame layout selector) physical sameWires
      (underWeight coefficient width) (underWeight modulus width) (weightCell ctx width)
      environment)

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Row
