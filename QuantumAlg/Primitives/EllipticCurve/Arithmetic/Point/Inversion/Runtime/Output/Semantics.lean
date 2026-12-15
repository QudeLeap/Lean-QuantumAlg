/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Output.Code
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary

/-!
# Complete CQ records for the actual full Work2 output correction

Every component below interprets the existing fully oriented output code.
Fresh classical mutations, restores, source copies and scratch clears remain
in chronological order. Each direction retains both actual flag-X phases.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.OutputCode

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution EncodedBit GateSpec ClassicalRoutines.CounterDispatch

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

/-- Actual copy, native branch and two-clear paths use the existing full output placement. -/
def nativeRecord (backwards : Bool)
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) :
    Store ctx × (nativeCode (services := services) role within sameWires refs scratch
      backwards body).Path :=
  StoredNative.record (allowAllocation := false) (services := services)
    (QubitLayout.canonical _) sameWires (FoldHalf.inputs (readWord refs.plus)) scratch
    (chunks role within backwards body) store

/-- Mathematical operator of the same actual supplied-scratch output-native code. -/
def nativeOperator (backwards : Bool)
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) (environment : OracleModel.empty.Interpretation) :
    UnitaryOperator ctx.register :=
  StoredNative.operator (allowAllocation := false) (services := services)
    (QubitLayout.canonical _) sameWires (FoldHalf.inputs (readWord refs.plus)) scratch
    (chunks role within backwards body) store environment

/-- Complete output-native execution preserves arbitrary old joint classical and quantum data. -/
lemma outputCode_native_execute (backwards : Bool)
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (nativeCode role within sameWires refs scratch backwards body).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (nativeOperator (services := services) role within sameWires refs scratch backwards body
          entry.1 environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let actual := nativeRecord (services := services)
              role within sameWires refs scratch backwards body entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  StoredNative.code_execute (allowAllocation := false) (QubitLayout.canonical _) sameWires
    (FoldHalf.inputs (readWord refs.plus)) scratch _ environment Reference state

/-- Actual paid plus mutation, complete native path, and both fresh restore results. -/
def reflectionRecord (backwards : Bool) (store : Store ctx) :
    Store ctx × (reflectionCode (services := services)
      role within sameWires refs scratch backwards).Path :=
  let first := Constants.Negative.negateStep (model := StoredBits.model services)
    refs.plus store false
  let middle := nativeRecord (services := services) role within sameWires refs scratch backwards
    (FoldCode.reflectionBody within) first.1
  let last := Constants.Negative.restoreStep (model := StoredBits.model services)
    refs.plus middle.1 false
  (last.1, (first.2, (middle.2, last.2)))

/-- The real native action reads the plus cell after its actual paid mutations. -/
def reflectionOperator (backwards : Bool) (store : Store ctx)
    (environment : OracleModel.empty.Interpretation) : UnitaryOperator ctx.register :=
  nativeOperator (services := services) role within sameWires refs scratch backwards
    (FoldCode.reflectionBody within)
    (Constants.Negative.negateStep (model := StoredBits.model services)
      refs.plus store false).1 environment

/-- Complete paid reflection CQ semantics retains every old and every new record. -/
lemma outputCode_reflection_execute (backwards : Bool)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (reflectionCode role within sameWires refs scratch backwards).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (reflectionOperator (services := services) role within sameWires refs scratch backwards
          entry.1 environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let actual := reflectionRecord (services := services)
              role within sameWires refs scratch backwards entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  change (Constants.Negative.aroundCode (model := StoredBits.model services) refs.plus
    (nativeCode role within sameWires refs scratch backwards
      (FoldCode.reflectionBody within))).execute environment Reference state = _
  rw [Constants.Negative.around_execute, outputCode_native_execute,
    ExecutionState.applyUnitary_mapClassical]
  simp only [State.mapHistory, ExecutionState.executionState_mapClassical_comp,
    Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- All three chronological paths of either existing output-correction direction. -/
def correctionRecord (backwards : Bool) (store : Store ctx) :
    Store ctx × ((flagCode (services := services) role within sameWires refs scratch backwards).seq
      ((reflectionCode (services := services) role within sameWires refs scratch backwards).seq
        (flagCode (services := services) role within sameWires refs scratch backwards))).Path :=
  let first := nativeRecord (services := services) role within sameWires refs scratch backwards
    FoldCode.flagBody store
  let middle := reflectionRecord (services := services)
    role within sameWires refs scratch backwards first.1
  let last := nativeRecord (services := services) role within sameWires refs scratch backwards
    FoldCode.flagBody middle.1
  (last.1, (first.2, (middle.2, last.2)))

/-- The three actual output actions read the preceding returned Stores in their true order. -/
def correctionOperator (backwards : Bool) (store : Store ctx)
    (environment : OracleModel.empty.Interpretation) : UnitaryOperator ctx.register :=
  let first := nativeRecord (services := services) role within sameWires refs scratch backwards
    FoldCode.flagBody store
  let middle := reflectionRecord (services := services)
    role within sameWires refs scratch backwards first.1
  nativeOperator (services := services) role within sameWires refs scratch backwards
      FoldCode.flagBody middle.1 environment *
    reflectionOperator (services := services) role within sameWires refs scratch backwards
      first.1 environment *
    nativeOperator (services := services) role within sameWires refs scratch backwards
      FoldCode.flagBody store environment

private def HasUnitaryRecord
    (environment : (StoredBits.model services).Environment)
    (code : Circuit (StoredBits.model services) ctx ctx false)
    (record : Store ctx → Store ctx × code.Path)
    (operator : Store ctx → UnitaryOperator ctx.register) : Prop :=
  ∀ (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)),
    code.execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (operator entry.1) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let actual := record entry.1
          (actual.1, (entry.2.1, (entry.2.2, actual.2))))

/-- The actual fixed X, reflection, X subtree has a full CQ equation in either fresh direction. -/
lemma outputCode_correction_execute (backwards : Bool)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    ((flagCode (services := services) role within sameWires refs scratch backwards).seq
      ((reflectionCode (services := services) role within sameWires refs scratch backwards).seq
        (flagCode (services := services) role within sameWires refs scratch backwards))).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (correctionOperator (services := services) role within sameWires refs scratch backwards
          entry.1 environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let actual := correctionRecord (services := services)
              role within sameWires refs scratch backwards entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  let flag := flagCode (services := services) role within sameWires refs scratch backwards
  let reflection := reflectionCode (services := services)
    role within sameWires refs scratch backwards
  let flagRecord : Store ctx → Store ctx × flag.Path :=
    nativeRecord (services := services)
      role within sameWires refs scratch backwards FoldCode.flagBody
  let middleRecord : Store ctx → Store ctx × reflection.Path :=
    reflectionRecord (services := services) role within sameWires refs scratch backwards
  let flagOperator : Store ctx → UnitaryOperator ctx.register := fun store =>
    nativeOperator (services := services) role within sameWires refs scratch backwards
      FoldCode.flagBody store environment.quantum
  let middleOperator : Store ctx → UnitaryOperator ctx.register := fun store =>
    reflectionOperator (services := services) role within sameWires refs scratch backwards
      store environment.quantum
  have flagEquation : HasUnitaryRecord environment flag flagRecord flagOperator :=
    outputCode_native_execute role within sameWires refs scratch backwards
      FoldCode.flagBody environment
  have middleEquation : HasUnitaryRecord environment reflection middleRecord middleOperator :=
    outputCode_reflection_execute role within sameWires refs scratch backwards environment
  let tailRecord := Circuit.sequenceStoreRecord reflection flag middleRecord flagRecord
  let tailOperator : Store ctx → UnitaryOperator ctx.register := fun store =>
    flagOperator (middleRecord store).1 * middleOperator store
  have tailEquation : HasUnitaryRecord environment (reflection.seq flag)
      tailRecord tailOperator :=
    Circuit.execute_sequenceStoreUnitaryRecord reflection flag middleRecord flagRecord
      middleOperator flagOperator environment middleEquation flagEquation
  have actual := Circuit.execute_sequenceStoreUnitaryRecord flag (reflection.seq flag)
    flagRecord tailRecord flagOperator tailOperator environment flagEquation tailEquation
    Reference state
  have combined := actual
  dsimp only [flag, reflection, flagRecord, middleRecord, flagOperator, middleOperator,
    tailRecord, tailOperator, Circuit.sequenceStoreRecord, correctionRecord,
    correctionOperator] at combined
  exact combined.trans (ExecutionState.executionState_mapClassical_congr _ rfl)

/-- Complete actual forward output record, including both flag paths. -/
def forwardRecord (store : Store ctx) :
    Store ctx × (forward (services := services) role within sameWires refs scratch).Path :=
  correctionRecord (services := services) role within sameWires refs scratch false store

/-- Mathematical operator of the actual three-phase forward correction. -/
def forwardOperator (store : Store ctx) (environment : OracleModel.empty.Interpretation) :
    UnitaryOperator ctx.register :=
  correctionOperator (services := services) role within sameWires refs scratch false
    store environment

/-- Full actual forward output CQ semantics preserves the complete ambient joint state. -/
lemma outputCode_forward_execute
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (forward (services := services) role within sameWires refs scratch).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (forwardOperator (services := services) role within sameWires refs scratch
          entry.1 environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let actual := forwardRecord (services := services)
              role within sameWires refs scratch entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  outputCode_correction_execute role within sameWires refs scratch false environment Reference state

/-- Fresh backward output record with its actual new mutations, source reads and restores. -/
def backwardRecord (store : Store ctx) :
    Store ctx × (backward (services := services) role within sameWires refs scratch).Path :=
  correctionRecord (services := services) role within sameWires refs scratch true store

/-- Fresh backward mathematical action evaluated on its real intermediate Stores. -/
def backwardOperator (store : Store ctx) (environment : OracleModel.empty.Interpretation) :
    UnitaryOperator ctx.register :=
  correctionOperator (services := services) role within sameWires refs scratch true
    store environment

/-- Fresh backward output CQ execution keeps every original and every new path record. -/
lemma outputCode_backward_execute
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (backward (services := services) role within sameWires refs scratch).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (backwardOperator (services := services) role within sameWires refs scratch
          entry.1 environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let actual := backwardRecord (services := services)
              role within sameWires refs scratch entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  outputCode_correction_execute role within sameWires refs scratch true environment Reference state

end

end Inversion.Runtime.OutputCode

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
