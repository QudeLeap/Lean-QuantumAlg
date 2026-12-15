/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Prepared.Program
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Clean.Execution
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.One.Record

/-!
# Complete records of paid inverse preparation and clean multiplication

The actual classical producer returns its full Store, hidden state and Path.
The same returned data feeds the original Clean instrument. Both lexical
cells, every incoming history and arbitrary reference blocks remain explicit.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Prepared

noncomputable section

open Execution Execution.Instrument ClassicalRoutines.Modular
open ClassicalRoutines.NumberTheory.Checked
open MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {width : Nat}

/-- A full actual classical record has identity quantum action and retains its returned Hidden. -/
private def classicalActual
    (code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment)
    (step : Store ctx × services.HiddenState → (Store ctx × services.HiddenState) × code.Path)
    (equation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      code.execute environment Reference state = state.mapClassical (fun original =>
        let next := step (original.1, original.2.1)
        (next.1.1, (next.1.2, (original.2.2, next.2))))) :
    RecordedInstrument code Unit environment where
  record original _ := step original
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

/-- The unchanged actual producer is represented without fixing a hidden service state. -/
def producerActual (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (status : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) : RecordedInstrument
      (Native.Shared.withCheckedInverse (model :=
        .quantum AlgorithmGate.model oracles BitWord.model services)
        coefficient modulus status inverse) Unit environment :=
  classicalActual _ environment
    (Native.Shared.One.record coefficient modulus status inverse environment)
    (Native.Shared.One.record_execute coefficient modulus status inverse environment)

/-- Both true lexical pushes precede the paid producer. -/
def entered (store : Store ctx) (width : Nat) : Store (preparedCtx ctx width) :=
  (Row.entered store width).pushWorkspace (inverseCtx ctx width).canonicalFreshKey .bit
    (inverseCtx ctx width).canonicalFreshKey_fresh

/-- The complete actual producer return is the input to the original Clean operator. -/
def produced (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (original : Store ctx × services.HiddenState) :=
  Native.Shared.One.record (under coefficient width) (under modulus width)
    (statusCell ctx width) (inverseCell ctx width) environment
    (entered original.1 width, original.2)

/-- The original Clean outcomes follow the real producer's complete returned Store and Hidden. -/
def bodyActual
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) : RecordedInstrument.Packed
      (positiveBody layout physical sameWires coefficient modulus) environment := by
  let last := Clean.positiveActual (ctx := preparedCtx ctx (width + 1))
    layout physical (prepared_wires physical sameWires) (under coefficient (width + 1))
    (Native.decisionRead (inverseCell ctx (width + 1))) (under modulus (width + 1)) environment
  letI : Fintype last.1 := last.2.1
  exact ((producerActual (under coefficient (width + 1)) (under modulus (width + 1))
    (statusCell ctx (width + 1)) (inverseCell ctx (width + 1)) environment).seq last.2.2).pack

/-- Actual allocation and release preserve every original record and history fiber. -/
def positiveActual
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) : RecordedInstrument.Packed
      (positiveProgram layout physical sameWires coefficient modulus) environment :=
  packedWorkspace ctx.canonicalFreshKey (.unsignedWord (width + 1)) ctx.canonicalFreshKey_fresh
    (packedWorkspace (inverseCtx ctx (width + 1)).canonicalFreshKey .bit
      (inverseCtx ctx (width + 1)).canonicalFreshKey_fresh
      (bodyActual layout physical sameWires coefficient modulus environment))

/-- Public width dispatch keeps the genuine empty-capacity identity/Unit record. -/
def actual (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    {width : Nat} → (layout : MAC.Frame encoding width) →
      (coefficient : CInputRef ctx (.unsignedWord width)) →
      (modulus : CInputRef ctx (.unsignedWord (width + 1))) →
      RecordedInstrument.Packed
        (program physical sameWires layout coefficient modulus) environment
  | 0, _, _, _ => (Capacity.identityInstrument environment).recorded.pack
  | _width + 1, layout, coefficient, modulus =>
      positiveActual layout physical sameWires coefficient modulus environment

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Prepared
