/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.Program

/-!
# The actual inverse clear on complete execution states

The matrix identity is exact in phase. Both real native instructions
append their original Unit path and retain Store, service state and old
History. These execution equalities assert no equality of ordered native
events, code size or cost; those belong to the actual common Chain AST.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

noncomputable section
open Execution

private lemma native_execute_eq_of_matrix {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (first second : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (environment : (Call.Control.model services).Environment)
    (same : first.matrix environment.quantum = second.matrix environment.quantum)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (Circuit.unitary (allowAllocation := false) (operations := BitWord.model)
        (classicalOracles := services) first).execute environment Reference state =
      (Circuit.unitary (allowAllocation := false) (operations := BitWord.model)
        (classicalOracles := services) second).execute environment Reference state := by
  rw [Circuit.execute_unitary (ctx := ctx) (services := services)
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
    (allowAllocation := false) (Reference := Reference) (H := History)
    environment state first]
  rw [Circuit.execute_unitary (ctx := ctx) (services := services)
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
    (allowAllocation := false) (Reference := Reference) (H := History)
    environment state second]
  rw [same]

/-- The actual inverse clear retains the same full native Unit record and whole joint state. -/
lemma sparse_inverse_clear_execute
    {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (data.physical.native (services := services)
        (Enable.inverseProgram capacity data.physical.stream data.physical.width
          data.physical.widthBound)).execute environment Reference state =
      (data.physical.native (services := services)
        (Enable.program capacity data.physical.stream data.physical.width
          data.physical.widthBound)).execute environment Reference state := by
  exact native_execute_eq_of_matrix (ctx := ctx) (services := services)
    (unitaryOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
      ctx.quantumLayout data.physical.sameWires
      (Enable.inverseProgram capacity data.physical.stream data.physical.width
        data.physical.widthBound))
    (unitaryOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
      ctx.quantumLayout data.physical.sameWires
      (Enable.program capacity data.physical.stream data.physical.width
        data.physical.widthBound)) environment
    (data.sparse_inverse_clear_placed_matrix environment.quantum) Reference state

/-- The interpreter's real four-type history computation, retaining both child paths. -/
private def sequenceHistory {Hidden Old First Second : Type}
    (history : Hidden × ((Old × First) × Second)) : Hidden × (Old × (First × Second)) :=
  (history.1, (history.2.1.1, (history.2.1.2, history.2.2)))

private lemma sequence_history_congr {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {Reference : Register} {History First Second : Type}
    [Fintype History] [Fintype First] [Fintype Second]
    {left right : State ctx Reference (services.HiddenState × ((History × First) × Second))}
    (same : left = right) :
    left.mapHistory (sequenceHistory (Hidden := services.HiddenState)
        (Old := History) (First := First) (Second := Second)) =
      right.mapHistory (sequenceHistory (Hidden := services.HiddenState)
        (Old := History) (First := First) (Second := Second)) := by
  exact congrArg
    (fun result : State ctx Reference (services.HiddenState × ((History × First) × Second)) =>
      result.mapHistory (sequenceHistory (Hidden := services.HiddenState)
        (Old := History) (First := First) (Second := Second))) same

/-- One original native instruction, with its independent original Unit path. -/
private def nativeUnitCode {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (program : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout) :
    Circuit (Call.Control.model services) ctx ctx false := .unitary program

/-- The actual right-associated pair of native instructions. -/
private def nativePairCode {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (first second : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout) :
    Circuit (Call.Control.model services) ctx ctx false :=
  (nativeUnitCode first).seq (nativeUnitCode second)

/-- The actual right-associated triple, retaining all three independent Unit paths. -/
private def nativeTripleCode {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (first second third : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout) :
    Circuit (Call.Control.model services) ctx ctx false :=
  (nativeUnitCode first).seq (nativePairCode second third)

/-- The actual right-associated four-instruction group; no path is compressed. -/
private def nativeQuadCode {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (first second third fourth : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout) :
    Circuit (Call.Control.model services) ctx ctx false :=
  (nativeUnitCode first).seq (nativeTripleCode second third fourth)

private lemma native_after_execute_eq_of_matrix {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (initial : Circuit (Call.Control.model services) ctx ctx false)
    (first second : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (environment : (Call.Control.model services).Environment)
    (same : first.matrix environment.quantum = second.matrix environment.quantum)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (initial.seq (Circuit.unitary (allowAllocation := false) (operations := BitWord.model)
      (classicalOracles := services) first)).execute environment Reference state =
      (initial.seq (Circuit.unitary (allowAllocation := false) (operations := BitWord.model)
        (classicalOracles := services) second)).execute environment Reference state := by
  have changed := native_execute_eq_of_matrix (ctx := ctx) (services := services)
    first second environment same Reference (History := History × initial.Path)
    (initial.execute environment Reference state)
  have mapped := sequence_history_congr (ctx := ctx) (services := services)
    (Reference := Reference) (History := History) (First := initial.Path) (Second := Unit)
    changed
  have left := Circuit.execute_seq (model := Call.Control.model services) (ctx := ctx)
    (middle := ctx) (post := ctx) (Reference := Reference) (H := History) environment initial
    (Circuit.unitary (allowAllocation := false) (operations := BitWord.model)
      (classicalOracles := services) first) state
  have right := Circuit.execute_seq (model := Call.Control.model services) (ctx := ctx)
    (middle := ctx) (post := ctx) (Reference := Reference) (H := History) environment initial
    (Circuit.unitary (allowAllocation := false) (operations := BitWord.model)
      (classicalOracles := services) second) state
  exact left.trans (mapped.trans right.symm)

private lemma native_pair_last_execute {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (first left right : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (environment : (Call.Control.model services).Environment)
    (same : left.matrix environment.quantum = right.matrix environment.quantum)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (nativePairCode (services := services) first left).execute environment Reference state =
      (nativePairCode (services := services) first right).execute
        environment Reference state := by
  exact native_after_execute_eq_of_matrix (nativeUnitCode first)
    left right environment same Reference state

private lemma native_triple_last_execute
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (first second left right : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (environment : (Call.Control.model services).Environment)
    (same : left.matrix environment.quantum = right.matrix environment.quantum)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (nativeTripleCode (services := services) first second left).execute
      environment Reference state =
      (nativeTripleCode (services := services) first second right).execute
        environment Reference state := by
  have changed := native_pair_last_execute second left right environment same Reference
    (History := History × Unit) ((nativeUnitCode first).execute environment Reference state)
  have mapped := sequence_history_congr (ctx := ctx) (services := services)
    (Reference := Reference) (History := History) (First := Unit)
    (Second := Unit × Unit) changed
  have before := Circuit.execute_seq (model := Call.Control.model services) (ctx := ctx)
    (middle := ctx) (post := ctx) (Reference := Reference) (H := History) environment
    (nativeUnitCode first) (nativePairCode second left) state
  have after := Circuit.execute_seq (model := Call.Control.model services) (ctx := ctx)
    (middle := ctx) (post := ctx) (Reference := Reference) (H := History) environment
    (nativeUnitCode first) (nativePairCode second right) state
  exact before.trans (mapped.trans after.symm)

private lemma native_quad_last_execute
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (first second third left right : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (environment : (Call.Control.model services).Environment)
    (same : left.matrix environment.quantum = right.matrix environment.quantum)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (nativeQuadCode (services := services) first second third left).execute
      environment Reference state =
      (nativeQuadCode (services := services) first second third right).execute
        environment Reference state := by
  have changed := native_triple_last_execute second third left right environment same Reference
    (History := History × Unit) ((nativeUnitCode first).execute environment Reference state)
  have mapped := sequence_history_congr (ctx := ctx) (services := services)
    (Reference := Reference) (History := History) (First := Unit)
    (Second := Unit × (Unit × Unit)) changed
  have before := Circuit.execute_seq (model := Call.Control.model services) (ctx := ctx)
    (middle := ctx) (post := ctx) (Reference := Reference) (H := History) environment
    (nativeUnitCode first) (nativeTripleCode second third left) state
  have after := Circuit.execute_seq (model := Call.Control.model services) (ctx := ctx)
    (middle := ctx) (post := ctx) (Reference := Reference) (H := History) environment
    (nativeUnitCode first) (nativeTripleCode second third right) state
  exact before.trans (mapped.trans after.symm)

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel}

/-- The actual complete placement of the original inverse clear program. -/
private def inverseClearNative :
    UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  (unitaryOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
      ctx.quantumLayout data.physical.sameWires
      (Enable.inverseProgram capacity data.physical.stream data.physical.width
        data.physical.widthBound))

/-- The actual complete placement of the original forward clear program. -/
private def forwardClearNative :
    UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  (unitaryOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
      ctx.quantumLayout data.physical.sameWires
      (Enable.program capacity data.physical.stream data.physical.width
        data.physical.widthBound))

/-- The actual complete placement of the original inverse normal test. -/
private def inverseNormalNative :
    UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  (unitaryOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
      ctx.quantumLayout data.physical.sameWires
      (Chain.Normal.inverseProgram capacity))

/-- The same actual full-context reflection instruction used by the existing child. -/
private def reflectionNative :
    UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  (Reflection.Sparse.native params data.physical.within data.physical)

private lemma clearNative_matrix (environment : OracleModel.empty.Interpretation) :
    data.inverseClearNative.matrix environment = data.forwardClearNative.matrix environment := by
  exact data.sparse_inverse_clear_placed_matrix environment

/-- The original whole preceding Code keeps every path when only its actual clear is replaced. -/
lemma sparse_inverse_clear_after_execute
    (initial : Circuit (Call.Control.model services) ctx ctx false)
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (initial.seq (data.physical.native (services := services)
        (Enable.inverseProgram capacity data.physical.stream data.physical.width
          data.physical.widthBound))).execute environment Reference state =
      (initial.seq (data.physical.native (services := services)
        (Enable.program capacity data.physical.stream data.physical.width
          data.physical.widthBound))).execute environment Reference state := by
  exact native_after_execute_eq_of_matrix (ctx := ctx) (services := services) initial
    (data.inverseClearNative)
    (data.forwardClearNative) environment
    (data.clearNative_matrix environment.quantum) Reference state

/-- The real reflection program followed by the same inverse clear used by the common Chain. -/
def inverseReflectionClearCode : Circuit (Call.Control.model services) ctx ctx false :=
  nativePairCode (data.reflectionNative)
    (data.inverseClearNative)

/-- Keep the actual normal inverse before reflection and the common Chain's inverse clear. -/
def inverseNormalReflectionCode : Circuit (Call.Control.model services) ctx ctx false :=
  nativeTripleCode (data.inverseNormalNative)
    (data.reflectionNative)
    (data.inverseClearNative)

/-- Keep all four genuine native instructions and their original independent Unit paths. -/
def inverseControlledReflectionCode : Circuit (Call.Control.model services) ctx ctx false :=
  nativeQuadCode (data.forwardClearNative)
    (data.inverseNormalNative)
    (data.reflectionNative)
    (data.inverseClearNative)

/-- The actual new reflection suffix retains the whole original joint execution state. -/
lemma sparse_inverse_reflection_clear_execute
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (data.inverseReflectionClearCode (services := services)).execute environment Reference state =
      (Inputs.reflectionClearCode (services := services) data.physical).execute
        environment Reference state := by
  exact data.sparse_inverse_clear_after_execute
    (Reflection.Sparse.code params data.physical.within (services := services) data.physical)
    environment Reference state

/-- The actual normal inverse and every old path remain before the same full reflection state. -/
lemma sparse_inverse_normal_reflection_execute
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (data.inverseNormalReflectionCode (services := services)).execute environment Reference state =
      (Inputs.normalReflectionCode (services := services) data.physical).execute
        environment Reference state := by
  exact native_triple_last_execute (ctx := ctx) (services := services)
    (data.inverseNormalNative)
    (data.reflectionNative)
    (data.inverseClearNative)
    (data.forwardClearNative) environment
    (data.clearNative_matrix environment.quantum) Reference state

/-- Every actual controlled-reflection instruction and complete old record survives the bridge. -/
lemma sparse_inverse_controlled_reflection_execute
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (show State ctx Reference
          (services.HiddenState × (History × (Unit × (Unit × (Unit × Unit))))) from
      (data.inverseControlledReflectionCode (services := services)).execute
        environment Reference state) =
      (show State ctx Reference
          (services.HiddenState × (History × (Unit × (Unit × (Unit × Unit))))) from
      (Inputs.controlledReflectionCode (services := services) data.physical).execute
        environment Reference state) := by
  exact native_quad_last_execute (ctx := ctx) (services := services)
    (data.forwardClearNative)
    (data.inverseNormalNative)
    (data.reflectionNative)
    (data.inverseClearNative)
    (data.forwardClearNative) environment
    (data.clearNative_matrix environment.quantum) Reference state

/-- The common Chain really consumes this complete four-instruction reflection continuation. -/
lemma common_reflection_code_actual :
    (data.commonChainChildren (services := services)).reflection =
      (data.source.code params data.physical.within (services := services) 3).seq
        (data.inverseControlledReflectionCode (services := services)) := rfl


end
end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
