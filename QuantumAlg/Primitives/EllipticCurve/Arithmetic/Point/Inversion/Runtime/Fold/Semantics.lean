/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Record
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary

/-!
# Complete chronological CQ semantics of the actual five-phase Fold

The operators below interpret the fixed programs and their existing
complete records. Each later operator reads the actual preceding Store.
The two flag phases remain distinct instructions and distinct path records.
No claim that a fresh reverse is the adjoint of a hybrid circuit is needed.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldCode

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution EncodedBit ClassicalRoutines.CounterDispatch

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

/-- Actual later actions multiply on the left and read their true chronological input Stores. -/
def forwardOperator (store : Store ctx) (environment : OracleModel.empty.Interpretation) :
    UnitaryOperator ctx.register :=
  let half := negativeRecord (services := services)
    role within sameWires scratch false refs.half (halfBody within) store
  let low := nativeRecord (services := services)
    role within sameWires scratch false (readWord refs.half) (lowBody within) half.1
  let firstFlag := nativeRecord (services := services)
    role within sameWires scratch false (readWord refs.half) flagBody low.1
  let secondFlag := nativeRecord (services := services)
    role within sameWires scratch false (readWord refs.half) flagBody firstFlag.1
  negativeOperator (services := services) role within sameWires scratch false refs.plus
      (reflectionBody within) secondFlag.1 environment *
    nativeOperator (services := services) role within sameWires scratch false
      (readWord refs.half) flagBody firstFlag.1 environment *
    nativeOperator (services := services) role within sameWires scratch false
      (readWord refs.half) flagBody low.1 environment *
    nativeOperator (services := services) role within sameWires scratch false
      (readWord refs.half) (lowBody within) half.1 environment *
    negativeOperator (services := services) role within sameWires scratch false refs.half
      (halfBody within) store environment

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

private lemma hasUnitaryRecord_seq
    (environment : (StoredBits.model services).Environment)
    (first second : Circuit (StoredBits.model services) ctx ctx false)
    (firstRecord : Store ctx → Store ctx × first.Path)
    (secondRecord : Store ctx → Store ctx × second.Path)
    (firstOperator secondOperator : Store ctx → UnitaryOperator ctx.register)
    (firstEquation : HasUnitaryRecord environment first firstRecord firstOperator)
    (secondEquation : HasUnitaryRecord environment second secondRecord secondOperator) :
    HasUnitaryRecord environment (first.seq second)
      (Circuit.sequenceStoreRecord first second firstRecord secondRecord)
      (fun store => secondOperator (firstRecord store).1 * firstOperator store) := by
  intro Reference History historyFinite state
  exact Circuit.execute_sequenceStoreUnitaryRecord first second firstRecord secondRecord
    firstOperator secondOperator environment firstEquation secondEquation Reference state

/-- The full subnormalized CQ equation retains every old joint block and all five actual paths. -/
lemma foldCode_forward_execute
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
            (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  let first := halfCode (services := services) role within sameWires refs scratch false
  let second := lowCode (services := services) role within sameWires refs scratch false
  let flag := flagCode (services := services) role within sameWires refs scratch false
  let last := reflectionCode (services := services) role within sameWires refs scratch false
  let firstRecord : Store ctx → Store ctx × first.Path :=
    negativeRecord (services := services)
      role within sameWires scratch false refs.half (halfBody within)
  let secondRecord : Store ctx → Store ctx × second.Path :=
    nativeRecord (services := services)
      role within sameWires scratch false (readWord refs.half) (lowBody within)
  let flagRecord : Store ctx → Store ctx × flag.Path :=
    nativeRecord (services := services)
      role within sameWires scratch false (readWord refs.half) flagBody
  let lastRecord : Store ctx → Store ctx × last.Path :=
    negativeRecord (services := services)
      role within sameWires scratch false refs.plus (reflectionBody within)
  let firstOperator : Store ctx → UnitaryOperator ctx.register := fun store =>
    negativeOperator (services := services) role within sameWires scratch false refs.half
      (halfBody within) store environment.quantum
  let secondOperator : Store ctx → UnitaryOperator ctx.register := fun store =>
    nativeOperator (services := services) role within sameWires scratch false
      (readWord refs.half) (lowBody within) store environment.quantum
  let flagOperator : Store ctx → UnitaryOperator ctx.register := fun store =>
    nativeOperator (services := services) role within sameWires scratch false
      (readWord refs.half) flagBody store environment.quantum
  let lastOperator : Store ctx → UnitaryOperator ctx.register := fun store =>
    negativeOperator (services := services) role within sameWires scratch false refs.plus
      (reflectionBody within) store environment.quantum
  have firstEquation : HasUnitaryRecord environment first firstRecord firstOperator :=
    negative_execute role within sameWires scratch false refs.half
      (halfBody within) environment
  have secondEquation : HasUnitaryRecord environment second secondRecord secondOperator :=
    native_execute role within sameWires scratch false (readWord refs.half)
      (lowBody within) environment
  have flagEquation : HasUnitaryRecord environment flag flagRecord flagOperator :=
    native_execute role within sameWires scratch false (readWord refs.half) flagBody environment
  have lastEquation : HasUnitaryRecord environment last lastRecord lastOperator :=
    negative_execute role within sameWires scratch false refs.plus
      (reflectionBody within) environment
  let tailRecord := Circuit.sequenceStoreRecord flag last flagRecord lastRecord
  let tailOperator : Store ctx → UnitaryOperator ctx.register := fun store =>
    lastOperator (flagRecord store).1 * flagOperator store
  have tailEquation : HasUnitaryRecord environment (flag.seq last) tailRecord tailOperator :=
    hasUnitaryRecord_seq environment flag last flagRecord lastRecord
      flagOperator lastOperator flagEquation lastEquation
  let middleRecord := Circuit.sequenceStoreRecord flag (flag.seq last) flagRecord tailRecord
  let middleOperator : Store ctx → UnitaryOperator ctx.register := fun store =>
    tailOperator (flagRecord store).1 * flagOperator store
  have middleEquation : HasUnitaryRecord environment (flag.seq (flag.seq last))
      middleRecord middleOperator :=
    hasUnitaryRecord_seq environment flag (flag.seq last) flagRecord tailRecord
      flagOperator tailOperator flagEquation tailEquation
  let restRecord := Circuit.sequenceStoreRecord second (flag.seq (flag.seq last))
    secondRecord middleRecord
  let restOperator : Store ctx → UnitaryOperator ctx.register := fun store =>
    middleOperator (secondRecord store).1 * secondOperator store
  have restEquation : HasUnitaryRecord environment (second.seq (flag.seq (flag.seq last)))
      restRecord restOperator :=
    hasUnitaryRecord_seq environment second (flag.seq (flag.seq last)) secondRecord middleRecord
      secondOperator middleOperator secondEquation middleEquation
  have actual := hasUnitaryRecord_seq environment first (second.seq (flag.seq (flag.seq last)))
    firstRecord restRecord firstOperator restOperator firstEquation restEquation
  have combined := actual Reference state
  dsimp only [first, second, flag, last, firstRecord, secondRecord,
    flagRecord, lastRecord, firstOperator, secondOperator, flagOperator, lastOperator,
    tailRecord, tailOperator, middleRecord, middleOperator, restRecord, restOperator,
    Circuit.sequenceStoreRecord, forward, forwardRecord, forwardOperator] at combined
  exact combined.trans (ExecutionState.executionState_mapClassical_congr _ rfl)

/-- Fresh reverse actions use their new paid records in reverse native-phase order. -/
def backwardOperator (store : Store ctx) (environment : OracleModel.empty.Interpretation) :
    UnitaryOperator ctx.register :=
  let reflection := negativeRecord (services := services)
    role within sameWires scratch true refs.plus (reflectionBody within) store
  let firstFlag := nativeRecord (services := services)
    role within sameWires scratch true (readWord refs.half) flagBody reflection.1
  let secondFlag := nativeRecord (services := services)
    role within sameWires scratch true (readWord refs.half) flagBody firstFlag.1
  let low := nativeRecord (services := services)
    role within sameWires scratch true (readWord refs.half) (lowBody within) secondFlag.1
  negativeOperator (services := services) role within sameWires scratch true refs.half
      (halfBody within) low.1 environment *
    nativeOperator (services := services) role within sameWires scratch true
      (readWord refs.half) (lowBody within) secondFlag.1 environment *
    nativeOperator (services := services) role within sameWires scratch true
      (readWord refs.half) flagBody firstFlag.1 environment *
    nativeOperator (services := services) role within sameWires scratch true
      (readWord refs.half) flagBody reflection.1 environment *
    negativeOperator (services := services) role within sameWires scratch true refs.plus
      (reflectionBody within) store environment

/-- Fresh backward CQ execution keeps every new classical result and the old joint state. -/
lemma foldCode_backward_execute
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
            (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  let first := reflectionCode (services := services) role within sameWires refs scratch true
  let flag := flagCode (services := services) role within sameWires refs scratch true
  let fourth := lowCode (services := services) role within sameWires refs scratch true
  let last := halfCode (services := services) role within sameWires refs scratch true
  let firstRecord : Store ctx → Store ctx × first.Path :=
    negativeRecord (services := services)
      role within sameWires scratch true refs.plus (reflectionBody within)
  let flagRecord : Store ctx → Store ctx × flag.Path :=
    nativeRecord (services := services)
      role within sameWires scratch true (readWord refs.half) flagBody
  let fourthRecord : Store ctx → Store ctx × fourth.Path :=
    nativeRecord (services := services)
      role within sameWires scratch true (readWord refs.half) (lowBody within)
  let lastRecord : Store ctx → Store ctx × last.Path :=
    negativeRecord (services := services)
      role within sameWires scratch true refs.half (halfBody within)
  let firstOperator : Store ctx → UnitaryOperator ctx.register := fun store =>
    negativeOperator (services := services) role within sameWires scratch true refs.plus
      (reflectionBody within) store environment.quantum
  let flagOperator : Store ctx → UnitaryOperator ctx.register := fun store =>
    nativeOperator (services := services) role within sameWires scratch true
      (readWord refs.half) flagBody store environment.quantum
  let fourthOperator : Store ctx → UnitaryOperator ctx.register := fun store =>
    nativeOperator (services := services) role within sameWires scratch true
      (readWord refs.half) (lowBody within) store environment.quantum
  let lastOperator : Store ctx → UnitaryOperator ctx.register := fun store =>
    negativeOperator (services := services) role within sameWires scratch true refs.half
      (halfBody within) store environment.quantum
  have firstEquation : HasUnitaryRecord environment first firstRecord firstOperator :=
    negative_execute role within sameWires scratch true refs.plus
      (reflectionBody within) environment
  have flagEquation : HasUnitaryRecord environment flag flagRecord flagOperator :=
    native_execute role within sameWires scratch true (readWord refs.half) flagBody environment
  have fourthEquation : HasUnitaryRecord environment fourth fourthRecord fourthOperator :=
    native_execute role within sameWires scratch true (readWord refs.half)
      (lowBody within) environment
  have lastEquation : HasUnitaryRecord environment last lastRecord lastOperator :=
    negative_execute role within sameWires scratch true refs.half (halfBody within) environment
  let tailRecord := Circuit.sequenceStoreRecord fourth last fourthRecord lastRecord
  let tailOperator : Store ctx → UnitaryOperator ctx.register := fun store =>
    lastOperator (fourthRecord store).1 * fourthOperator store
  have tailEquation : HasUnitaryRecord environment (fourth.seq last) tailRecord tailOperator :=
    hasUnitaryRecord_seq environment fourth last fourthRecord lastRecord
      fourthOperator lastOperator fourthEquation lastEquation
  let middleRecord := Circuit.sequenceStoreRecord flag (fourth.seq last) flagRecord tailRecord
  let middleOperator : Store ctx → UnitaryOperator ctx.register := fun store =>
    tailOperator (flagRecord store).1 * flagOperator store
  have middleEquation : HasUnitaryRecord environment (flag.seq (fourth.seq last))
      middleRecord middleOperator :=
    hasUnitaryRecord_seq environment flag (fourth.seq last) flagRecord tailRecord
      flagOperator tailOperator flagEquation tailEquation
  let restRecord := Circuit.sequenceStoreRecord flag (flag.seq (fourth.seq last))
    flagRecord middleRecord
  let restOperator : Store ctx → UnitaryOperator ctx.register := fun store =>
    middleOperator (flagRecord store).1 * flagOperator store
  have restEquation : HasUnitaryRecord environment (flag.seq (flag.seq (fourth.seq last)))
      restRecord restOperator :=
    hasUnitaryRecord_seq environment flag (flag.seq (fourth.seq last)) flagRecord middleRecord
      flagOperator middleOperator flagEquation middleEquation
  have actual := hasUnitaryRecord_seq environment first (flag.seq (flag.seq (fourth.seq last)))
    firstRecord restRecord firstOperator restOperator firstEquation restEquation
  have combined := actual Reference state
  dsimp only [first, flag, fourth, last, firstRecord, flagRecord, fourthRecord, lastRecord,
    firstOperator, flagOperator, fourthOperator, lastOperator, tailRecord, tailOperator,
    middleRecord, middleOperator, restRecord, restOperator, Circuit.sequenceStoreRecord,
    backward, backwardRecord, backwardOperator] at combined
  exact combined.trans (ExecutionState.executionState_mapClassical_congr _ rfl)

end

end Inversion.Runtime.FoldCode

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
