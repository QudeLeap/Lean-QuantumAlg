/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Program
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Prepared.Record
import all QuantumAlg.Core.Execution.Classical.Iteration
import all QuantumAlg.Components.Classical.Modular.NativePower.ScopedLaws

/-! # Actual paid selected-power record support

Only public widths/positions and physical placement construct code. The original
base and full modulus remain actual reads; unit powers and inverse values are
interpretations of the real returned Store, never constructor promises.
-/

namespace QuantumAlg.MAU.Exponentiation.Gidney.Measured.Runtime.Power
noncomputable section
open Execution Execution.Instrument EncodedBit ClassicalRoutines.Modular
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction
attribute [local instance] Classical.decEq
variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {width : Nat}

/-- The unchanged native square returns its actual Store and Path without changing Hidden. -/
def squareRecord (current : CWriteRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :=
  Circuit.preserveHiddenRecord (model := Model oracles services)
    (NativePower.scopedMultiplyStep (model := Model oracles services)
      (NativePower.wordRead current) (NativePower.wordRead current) modulus current)

/-- Every real chronological square Path and intermediate Store remain in the finite iterate. -/
def loopRecord (current : CWriteRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (count : Nat)
    (before : Store ctx × services.HiddenState) :
    (Store ctx × services.HiddenState) ×
      (Circuit.iterate count (square (oracles := oracles) (services := services)
        current modulus)).Path :=
  ((fun (state : Store ctx × services.HiddenState) => (squareRecord (oracles := oracles)
    (services := services) current modulus state).1)^[count] before,
    fun index => (squareRecord (oracles := oracles) (services := services) current modulus
      ((fun (state : Store ctx × services.HiddenState) => (squareRecord (oracles := oracles)
        (services := services) current modulus state).1)^[index.val] before)).2)

/-- One actual copy and the original iterate record share their true returned Store. -/
def prefixRecord (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (current : CWriteRef ctx (.unsignedWord width)) (index : Nat) :=
  Circuit.sequenceRecord (BitWord.instruction (execution := Model oracles services)
    (loadOp base current)) (.iterate index (square (oracles := oracles) (services := services)
      current modulus))
    (Circuit.preserveHiddenRecord (model := Model oracles services)
      (BitWord.instructionStep (execution := Model oracles services) (loadOp base current)))
    (loopRecord (oracles := oracles) (services := services) current modulus index)

/-- Alias-safe squaring preserves complete quantum-reference blocks and original histories. -/
lemma square_execute (current : CWriteRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (Model oracles services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (square (oracles := oracles) (services := services) current modulus).execute environment
      Reference state =
      state.mapClassical (fun entry =>
        let next := squareRecord (oracles := oracles) (services := services) current modulus
          (entry.1, entry.2.1)
        (next.1.1, (next.1.2, (entry.2.2, next.2)))) := by
  exact (NativePower.nativePower_scopedMultiply_execute (model := Model oracles services)
    (environment := environment) (NativePower.wordRead current) (NativePower.wordRead current)
    modulus current Reference state).trans (ExecutionState.executionState_mapClassical_congr _ rfl)

/-- The actual copy and finite square iterate retain the complete Store/Hidden/History record. -/
lemma prefix_execute (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (current : CWriteRef ctx (.unsignedWord width)) (index : Nat)
    (environment : (Model oracles services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (preparation (oracles := oracles) (services := services) base modulus current index).execute
      environment Reference state =
      state.mapClassical (fun entry =>
        let next := prefixRecord (oracles := oracles) (services := services) base modulus current
          index (entry.1, entry.2.1)
        (next.1.1, (next.1.2, (entry.2.2, next.2)))) := by
  refine Circuit.execute_sequenceRecord _ _ environment _ _ ?_ ?_ Reference state
  · intro reference history _ initial
    exact (BitWord.bitWord_instruction_execute (execution := Model oracles services)
      (loadOp base current) environment initial).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  · intro reference history _ initial
    exact (Circuit.execute_iterate_mapClassical environment (square (oracles := oracles)
      (services := services) current modulus)
      (squareRecord (oracles := oracles) (services := services) current modulus) (square_execute
        current modulus environment)
      index reference initial).trans (ExecutionState.executionState_mapClassical_congr _ rfl)

/-- The actual lexical entry and full paid prefix return are the measured child input. -/
def enteredResult (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (index : Nat)
    (original : Store ctx × services.HiddenState) :=
  prefixRecord (oracles := oracles) (services := services)
    (Row.underWeight base width) (Row.underWeight modulus width) (Row.weightCell ctx width)
    index (Row.entered original.1 width, original.2)

/-- The exact paid prefix return feeds the original Prepared instrument and real lexical scope. -/
def positiveActual (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (environment : (Model oracles services).Environment) : RecordedInstrument.Packed
      (positiveProgram (oracles := oracles) (services := services) layout physical sameWires base
      modulus index) environment := by
  let last := Prepared.positiveActual (oracles := oracles)
      (services := services) (ctx := Row.weightCtx ctx (width + 1)) layout physical
    (scope_wires physical sameWires) (NativePower.wordRead (Row.weightCell ctx (width + 1)))
    (Row.underWeight modulus (width + 1)) environment
  let : Fintype last.1 := last.2.1
  exact packedWorkspace ctx.canonicalFreshKey (.unsignedWord (width + 1))
    ctx.canonicalFreshKey_fresh
    ((Prepared.classicalActual _ environment
      (prefixRecord (oracles := oracles) (services := services) (Row.underWeight base (width +
        1)) (Row.underWeight modulus (width + 1))
        (Row.weightCell ctx (width + 1)) index)
      (prefix_execute _ _ _ _ environment)).seq last.2.2).pack


/-- The actual identity/Unit or positive measured record follows only public width dispatch. -/
def actual (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (index : Nat)
    (environment : (Model oracles services).Environment) :
    {width : Nat} → (layout : MAC.Frame encoding width) →
      (base : CInputRef ctx (.unsignedWord width)) →
      (modulus : CInputRef ctx (.unsignedWord (width + 1))) →
      RecordedInstrument.Packed (program physical sameWires index layout base modulus) environment
  | 0, _, _, _ => (Capacity.identityInstrument environment).recorded.pack
  | _width + 1, layout, base, modulus =>
      positiveActual (oracles := oracles) (services := services) layout physical sameWires base
      modulus index environment

end
end QuantumAlg.MAU.Exponentiation.Gidney.Measured.Runtime.Power
