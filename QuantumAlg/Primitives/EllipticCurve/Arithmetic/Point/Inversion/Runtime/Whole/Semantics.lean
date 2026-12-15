/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Record

/-!
# Complete six-stage CQ semantics of the actual full fixed-width EEA programs

Each composition uses the actual preceding returned Store. Forward and
fresh backward retain every native and classical path, Hidden, old History,
and arbitrary external Reference. These are total execution equations;
no arithmetic inverse, restoration or phase identity is assumed.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution EncodedBit GateSpec ClassicalRoutines.CounterDispatch
open MAU.Inversion MAU.Inversion.SharedEEA

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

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

private def pairedRecord
    (first second : Circuit (StoredBits.model services) ctx ctx false)
    (firstRecord : Store ctx → Store ctx × first.Path)
    (secondRecord : Store ctx → Store ctx × second.Path) :
    Store ctx → Store ctx × (first.seq second).Path :=
  Circuit.sequenceStoreRecord (model := StoredBits.model services)
    (ctx := ctx) (allowAllocation := false) first second firstRecord secondRecord

private def pairedOperator
    (first : Circuit (StoredBits.model services) ctx ctx false)
    (firstRecord : Store ctx → Store ctx × first.Path)
    (firstOperator secondOperator : Store ctx → UnitaryOperator ctx.register) :
    Store ctx → UnitaryOperator ctx.register := fun store =>
  secondOperator (firstRecord store).1 * firstOperator store

private lemma pairedEquation
    (environment : (StoredBits.model services).Environment)
    (first second : Circuit (StoredBits.model services) ctx ctx false)
    (firstRecord : Store ctx → Store ctx × first.Path)
    (secondRecord : Store ctx → Store ctx × second.Path)
    (firstOperator secondOperator : Store ctx → UnitaryOperator ctx.register)
    (firstEquation : HasUnitaryRecord environment first firstRecord firstOperator)
    (secondEquation : HasUnitaryRecord environment second secondRecord secondOperator) :
    HasUnitaryRecord environment (first.seq second)
      (pairedRecord first second firstRecord secondRecord)
      (pairedOperator first firstRecord firstOperator secondOperator) :=
  hasUnitaryRecord_seq (ctx := ctx) (services := services) environment
    first second firstRecord secondRecord firstOperator secondOperator firstEquation secondEquation

private def tripleRecord
    (first second third : Circuit (StoredBits.model services) ctx ctx false)
    (firstRecord : Store ctx → Store ctx × first.Path)
    (secondRecord : Store ctx → Store ctx × second.Path)
    (thirdRecord : Store ctx → Store ctx × third.Path) :
    Store ctx → Store ctx × (first.seq (second.seq third)).Path :=
  Circuit.sequenceStoreRecord (model := StoredBits.model services)
    (ctx := ctx) (allowAllocation := false) first (second.seq third) firstRecord
      (pairedRecord second third secondRecord thirdRecord)

private def tripleOperator
    (first second : Circuit (StoredBits.model services) ctx ctx false)
    (firstRecord : Store ctx → Store ctx × first.Path)
    (secondRecord : Store ctx → Store ctx × second.Path)
    (firstOperator secondOperator thirdOperator : Store ctx → UnitaryOperator ctx.register) :
    Store ctx → UnitaryOperator ctx.register := fun store =>
  pairedOperator second secondRecord secondOperator thirdOperator (firstRecord store).1 *
    firstOperator store

private lemma tripleEquation
    (environment : (StoredBits.model services).Environment)
    (first second third : Circuit (StoredBits.model services) ctx ctx false)
    (firstRecord : Store ctx → Store ctx × first.Path)
    (secondRecord : Store ctx → Store ctx × second.Path)
    (thirdRecord : Store ctx → Store ctx × third.Path)
    (firstOperator secondOperator thirdOperator : Store ctx → UnitaryOperator ctx.register)
    (firstEquation : HasUnitaryRecord environment first firstRecord firstOperator)
    (secondEquation : HasUnitaryRecord environment second secondRecord secondOperator)
    (thirdEquation : HasUnitaryRecord environment third thirdRecord thirdOperator) :
    HasUnitaryRecord environment (first.seq (second.seq third))
      (tripleRecord first second third firstRecord secondRecord thirdRecord)
      (tripleOperator first second firstRecord secondRecord
        firstOperator secondOperator thirdOperator) :=
  hasUnitaryRecord_seq (ctx := ctx) (services := services) environment
    first (second.seq third) firstRecord (pairedRecord second third secondRecord thirdRecord)
    firstOperator (pairedOperator second secondRecord secondOperator thirdOperator)
    firstEquation (pairedEquation (ctx := ctx) (services := services) environment second third
      secondRecord thirdRecord secondOperator thirdOperator secondEquation thirdEquation)

private def lengthChunks (width capacity : Nat) :
    List (StoredNative.Chunk (MAU.Inversion.SharedEEA.encoding width) capacity) :=
  [⟨none, InitialLengthWrite.gates width⟩]

private def lengthSourceOperator (backwards : Bool) (store : Store ctx)
    (environment : OracleModel.empty.Interpretation) : UnitaryOperator ctx.register :=
  sourceOperator (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires refs scratch backwards (lengthChunks width (w + 1)) store environment

private def quadRecord
    (c1 c2 c3 c4 : Circuit (StoredBits.model services) ctx ctx false)
    (r1 : Store ctx → Store ctx × c1.Path)
    (r2 : Store ctx → Store ctx × c2.Path)
    (r3 : Store ctx → Store ctx × c3.Path)
    (r4 : Store ctx → Store ctx × c4.Path)
    : Store ctx → Store ctx × (c1.seq (c2.seq (c3.seq (c4)))).Path :=
  Circuit.sequenceStoreRecord (model := StoredBits.model services)
    (ctx := ctx) (allowAllocation := false) c1 (c2.seq (c3.seq (c4))) r1
      (tripleRecord c2 c3 c4 r2 r3 r4)

private def quadOperator
    (c1 c2 c3 : Circuit (StoredBits.model services) ctx ctx false)
    (r1 : Store ctx → Store ctx × c1.Path)
    (r2 : Store ctx → Store ctx × c2.Path)
    (r3 : Store ctx → Store ctx × c3.Path)
    (u1 u2 u3 u4 : Store ctx → UnitaryOperator ctx.register)
    : Store ctx → UnitaryOperator ctx.register := fun store =>
  tripleOperator c2 c3 r2 r3 u2 u3 u4 (r1 store).1 * u1 store

private lemma quadEquation
    (environment : (StoredBits.model services).Environment)
    (c1 c2 c3 c4 : Circuit (StoredBits.model services) ctx ctx false)
    (r1 : Store ctx → Store ctx × c1.Path)
    (r2 : Store ctx → Store ctx × c2.Path)
    (r3 : Store ctx → Store ctx × c3.Path)
    (r4 : Store ctx → Store ctx × c4.Path)
    (u1 u2 u3 u4 : Store ctx → UnitaryOperator ctx.register)
    (e1 : HasUnitaryRecord environment c1 r1 u1)
    (e2 : HasUnitaryRecord environment c2 r2 u2)
    (e3 : HasUnitaryRecord environment c3 r3 u3)
    (e4 : HasUnitaryRecord environment c4 r4 u4)
    : HasUnitaryRecord environment (c1.seq (c2.seq (c3.seq (c4))))
      (quadRecord c1 c2 c3 c4 r1 r2 r3 r4)
      (quadOperator c1 c2 c3 r1 r2 r3 u1 u2 u3 u4) :=
  hasUnitaryRecord_seq (ctx := ctx) (services := services) environment
    c1 (c2.seq (c3.seq (c4))) r1 (tripleRecord c2 c3 c4 r2 r3 r4)
    u1 (tripleOperator c2 c3 r2 r3 u2 u3 u4)
    e1 (tripleEquation (ctx := ctx) (services := services) environment
      c2 c3 c4 r2 r3 r4 u2 u3 u4 e2 e3 e4)

private def quintRecord
    (c1 c2 c3 c4 c5 : Circuit (StoredBits.model services) ctx ctx false)
    (r1 : Store ctx → Store ctx × c1.Path)
    (r2 : Store ctx → Store ctx × c2.Path)
    (r3 : Store ctx → Store ctx × c3.Path)
    (r4 : Store ctx → Store ctx × c4.Path)
    (r5 : Store ctx → Store ctx × c5.Path)
    : Store ctx → Store ctx × (c1.seq (c2.seq (c3.seq (c4.seq (c5))))).Path :=
  Circuit.sequenceStoreRecord (model := StoredBits.model services)
    (ctx := ctx) (allowAllocation := false) c1 (c2.seq (c3.seq (c4.seq (c5)))) r1
      (quadRecord c2 c3 c4 c5 r2 r3 r4 r5)

private def quintOperator
    (c1 c2 c3 c4 : Circuit (StoredBits.model services) ctx ctx false)
    (r1 : Store ctx → Store ctx × c1.Path)
    (r2 : Store ctx → Store ctx × c2.Path)
    (r3 : Store ctx → Store ctx × c3.Path)
    (r4 : Store ctx → Store ctx × c4.Path)
    (u1 u2 u3 u4 u5 : Store ctx → UnitaryOperator ctx.register)
    : Store ctx → UnitaryOperator ctx.register := fun store =>
  quadOperator c2 c3 c4 r2 r3 r4 u2 u3 u4 u5 (r1 store).1 * u1 store

private lemma quintEquation
    (environment : (StoredBits.model services).Environment)
    (c1 c2 c3 c4 c5 : Circuit (StoredBits.model services) ctx ctx false)
    (r1 : Store ctx → Store ctx × c1.Path)
    (r2 : Store ctx → Store ctx × c2.Path)
    (r3 : Store ctx → Store ctx × c3.Path)
    (r4 : Store ctx → Store ctx × c4.Path)
    (r5 : Store ctx → Store ctx × c5.Path)
    (u1 u2 u3 u4 u5 : Store ctx → UnitaryOperator ctx.register)
    (e1 : HasUnitaryRecord environment c1 r1 u1)
    (e2 : HasUnitaryRecord environment c2 r2 u2)
    (e3 : HasUnitaryRecord environment c3 r3 u3)
    (e4 : HasUnitaryRecord environment c4 r4 u4)
    (e5 : HasUnitaryRecord environment c5 r5 u5)
    : HasUnitaryRecord environment (c1.seq (c2.seq (c3.seq (c4.seq (c5)))))
      (quintRecord c1 c2 c3 c4 c5 r1 r2 r3 r4 r5)
      (quintOperator c1 c2 c3 c4 r1 r2 r3 r4 u1 u2 u3 u4 u5) :=
  hasUnitaryRecord_seq (ctx := ctx) (services := services) environment
    c1 (c2.seq (c3.seq (c4.seq (c5)))) r1 (quadRecord c2 c3 c4 c5 r2 r3 r4 r5)
    u1 (quadOperator c2 c3 c4 r2 r3 r4 u2 u3 u4 u5)
    e1 (quadEquation (ctx := ctx) (services := services) environment
      c2 c3 c4 c5 r2 r3 r4 r5 u2 u3 u4 u5 e2 e3 e4 e5)

private lemma sourceEquation (backwards : Bool)
    (body : List (StoredNative.Chunk (MAU.Inversion.SharedEEA.encoding width) (w + 1)))
    (environment : (StoredBits.model services).Environment) :
    HasUnitaryRecord environment
      (sourceCode (services := services) role within sameWires refs scratch backwards body)
      (sourceRecord (services := services) role within sameWires refs scratch backwards body)
      (fun store => sourceOperator (services := services)
        role within sameWires refs scratch backwards body store environment.quantum) :=
  whole_source_execute role within sameWires refs scratch backwards body environment

private lemma coreEquation (backwards : Bool)
    (environment : (StoredBits.model services).Environment) :
    HasUnitaryRecord environment
      (coreCode (services := services) role within sameWires backwards)
      (coreRecord (services := services) role within sameWires backwards)
      (fun _ => coreOperator role within sameWires backwards environment.quantum) :=
  whole_core_execute role within sameWires backwards environment

private lemma foldForwardEquation (environment : (StoredBits.model services).Environment) :
    HasUnitaryRecord environment
      (FoldCode.forward (services := services) role within sameWires refs scratch)
      (FoldCode.forwardRecord (services := services) role within sameWires refs scratch)
      (fun store => FoldCode.forwardOperator (services := services)
        role within sameWires refs scratch store environment.quantum) :=
  FoldCode.foldCode_forward_execute role within sameWires refs scratch environment

private lemma foldBackwardEquation (environment : (StoredBits.model services).Environment) :
    HasUnitaryRecord environment
      (FoldCode.backward (services := services) role within sameWires refs scratch)
      (FoldCode.backwardRecord (services := services) role within sameWires refs scratch)
      (fun store => FoldCode.backwardOperator (services := services)
        role within sameWires refs scratch store environment.quantum) :=
  FoldCode.foldCode_backward_execute role within sameWires refs scratch environment

private lemma outputForwardEquation (environment : (StoredBits.model services).Environment) :
    HasUnitaryRecord environment
      (OutputCode.forward (services := services) role within sameWires refs scratch)
      (OutputCode.forwardRecord (services := services) role within sameWires refs scratch)
      (fun store => OutputCode.forwardOperator (services := services)
        role within sameWires refs scratch store environment.quantum) :=
  OutputCode.outputCode_forward_execute role within sameWires refs scratch environment

private lemma outputBackwardEquation (environment : (StoredBits.model services).Environment) :
    HasUnitaryRecord environment
      (OutputCode.backward (services := services) role within sameWires refs scratch)
      (OutputCode.backwardRecord (services := services) role within sameWires refs scratch)
      (fun store => OutputCode.backwardOperator (services := services)
        role within sameWires refs scratch store environment.quantum) :=
  OutputCode.outputCode_backward_execute role within sameWires refs scratch environment

private def sixRecord
    (c1 c2 c3 c4 c5 c6 : Circuit (StoredBits.model services) ctx ctx false)
    (r1 : Store ctx → Store ctx × c1.Path)
    (r2 : Store ctx → Store ctx × c2.Path)
    (r3 : Store ctx → Store ctx × c3.Path)
    (r4 : Store ctx → Store ctx × c4.Path)
    (r5 : Store ctx → Store ctx × c5.Path)
    (r6 : Store ctx → Store ctx × c6.Path)
    : Store ctx → Store ctx × (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6)))))).Path :=
  Circuit.sequenceStoreRecord (model := StoredBits.model services)
    (ctx := ctx) (allowAllocation := false) c1 (c2.seq (c3.seq (c4.seq (c5.seq (c6))))) r1
      (quintRecord c2 c3 c4 c5 c6 r2 r3 r4 r5 r6)

private def sixOperator
    (c1 c2 c3 c4 c5 : Circuit (StoredBits.model services) ctx ctx false)
    (r1 : Store ctx → Store ctx × c1.Path)
    (r2 : Store ctx → Store ctx × c2.Path)
    (r3 : Store ctx → Store ctx × c3.Path)
    (r4 : Store ctx → Store ctx × c4.Path)
    (r5 : Store ctx → Store ctx × c5.Path)
    (u1 u2 u3 u4 u5 u6 : Store ctx → UnitaryOperator ctx.register)
    : Store ctx → UnitaryOperator ctx.register := fun store =>
  quintOperator c2 c3 c4 c5 r2 r3 r4 r5 u2 u3 u4 u5 u6 (r1 store).1 * u1 store

private lemma sixEquation
    (environment : (StoredBits.model services).Environment)
    (c1 c2 c3 c4 c5 c6 : Circuit (StoredBits.model services) ctx ctx false)
    (r1 : Store ctx → Store ctx × c1.Path)
    (r2 : Store ctx → Store ctx × c2.Path)
    (r3 : Store ctx → Store ctx × c3.Path)
    (r4 : Store ctx → Store ctx × c4.Path)
    (r5 : Store ctx → Store ctx × c5.Path)
    (r6 : Store ctx → Store ctx × c6.Path)
    (u1 u2 u3 u4 u5 u6 : Store ctx → UnitaryOperator ctx.register)
    (e1 : HasUnitaryRecord environment c1 r1 u1)
    (e2 : HasUnitaryRecord environment c2 r2 u2)
    (e3 : HasUnitaryRecord environment c3 r3 u3)
    (e4 : HasUnitaryRecord environment c4 r4 u4)
    (e5 : HasUnitaryRecord environment c5 r5 u5)
    (e6 : HasUnitaryRecord environment c6 r6 u6)
    : HasUnitaryRecord environment (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6))))))
      (sixRecord c1 c2 c3 c4 c5 c6 r1 r2 r3 r4 r5 r6)
      (sixOperator c1 c2 c3 c4 c5 r1 r2 r3 r4 r5 u1 u2 u3 u4 u5 u6) := by
  exact hasUnitaryRecord_seq (ctx := ctx) (services := services) environment
    c1 (c2.seq (c3.seq (c4.seq (c5.seq (c6))))) r1 (quintRecord c2 c3 c4 c5 c6 r2 r3 r4 r5 r6)
    u1 (quintOperator c2 c3 c4 c5 r2 r3 r4 r5 u2 u3 u4 u5 u6)
    e1 (quintEquation (ctx := ctx) (services := services) environment
      c2 c3 c4 c5 c6 r2 r3 r4 r5 r6 u2 u3 u4 u5 u6 e2 e3 e4 e5 e6)

private lemma mainEquation (backwards : Bool)
    (environment : (StoredBits.model services).Environment) :
    HasUnitaryRecord environment
      (mainCode (services := services) role within sameWires refs scratch backwards)
      (sourceRecord (services := services) role within sameWires refs scratch backwards
        (Runtime.sourceLoadChunks within))
      (fun store => sourceOperator (services := services) role within sameWires refs scratch
        backwards (Runtime.sourceLoadChunks within) store environment.quantum) :=
  sourceEquation (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires refs scratch backwards (Runtime.sourceLoadChunks within) environment

private lemma unloadEquation (backwards : Bool)
    (environment : (StoredBits.model services).Environment) :
    HasUnitaryRecord environment
      (unloadCode (services := services) role within sameWires refs scratch backwards)
      (sourceRecord (services := services) role within sameWires refs scratch backwards
        (UnloadSource.outputChunks within))
      (fun store => sourceOperator (services := services) role within sameWires refs scratch
        backwards (UnloadSource.outputChunks within) store environment.quantum) :=
  sourceEquation (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires refs scratch backwards (UnloadSource.outputChunks within) environment

private lemma lengthEquation (backwards : Bool)
    (environment : (StoredBits.model services).Environment) :
    HasUnitaryRecord environment
      (lengthCode (services := services) role within sameWires refs scratch backwards)
      (sourceRecord (services := services) role within sameWires refs scratch backwards
        (lengthChunks width (w + 1)))
      (fun store => lengthSourceOperator (services := services)
        role within sameWires refs scratch backwards store environment.quantum) :=
  sourceEquation (w := w) (width := width) (ctx := ctx) (services := services)
    role within sameWires refs scratch backwards (lengthChunks width (w + 1)) environment

private lemma completeForwardEquation
    (environment : (StoredBits.model services).Environment) :
    HasUnitaryRecord environment
      (forward (services := services) role within sameWires refs scratch)
      (forwardRecord (services := services) role within sameWires refs scratch)
      (fun store => forwardOperator (services := services)
        role within sameWires refs scratch store environment.quantum) := by
  let c1 := mainCode (services := services) role within sameWires refs scratch false
  let c2 := FoldCode.forward (services := services) role within sameWires refs scratch
  let c3 := lengthCode (services := services) role within sameWires refs scratch false
  let c4 := coreCode (services := services) role within sameWires false
  let c5 := OutputCode.forward (services := services) role within sameWires refs scratch
  let c6 := unloadCode (services := services) role within sameWires refs scratch false
  let r1 : Store ctx → Store ctx × c1.Path :=
    sourceRecord (services := services) role within sameWires refs scratch false
      (Runtime.sourceLoadChunks within)
  let r2 : Store ctx → Store ctx × c2.Path :=
    FoldCode.forwardRecord (services := services) role within sameWires refs scratch
  let r3 : Store ctx → Store ctx × c3.Path :=
    sourceRecord (services := services) role within sameWires refs scratch false
      (lengthChunks width (w + 1))
  let r4 : Store ctx → Store ctx × c4.Path :=
    coreRecord (services := services) role within sameWires false
  let r5 : Store ctx → Store ctx × c5.Path :=
    OutputCode.forwardRecord (services := services) role within sameWires refs scratch
  let r6 : Store ctx → Store ctx × c6.Path :=
    sourceRecord (services := services) role within sameWires refs scratch false
      (UnloadSource.outputChunks within)
  let u1 : Store ctx → UnitaryOperator ctx.register := fun store =>
    sourceOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch false
      (Runtime.sourceLoadChunks within) store environment.quantum
  let u2 : Store ctx → UnitaryOperator ctx.register := fun store =>
    FoldCode.forwardOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch store environment.quantum
  let u3 : Store ctx → UnitaryOperator ctx.register := fun store =>
    lengthSourceOperator (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch false
      store environment.quantum
  let u4 : Store ctx → UnitaryOperator ctx.register := fun _ =>
    coreOperator (w := w) (width := width) (ctx := ctx) role within sameWires false
      environment.quantum
  let u5 : Store ctx → UnitaryOperator ctx.register := fun store =>
    OutputCode.forwardOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch store environment.quantum
  let u6 : Store ctx → UnitaryOperator ctx.register := fun store =>
    sourceOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch false
      (UnloadSource.outputChunks within) store environment.quantum
  have e1 : HasUnitaryRecord environment c1 r1 u1 :=
    mainEquation (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch false environment
  have e2 : HasUnitaryRecord environment c2 r2 u2 :=
    foldForwardEquation (w := w) (width := width) (ctx := ctx)
      (services := services)
      role within sameWires refs scratch environment
  have e3 : HasUnitaryRecord environment c3 r3 u3 :=
    lengthEquation (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch false environment
  have e4 : HasUnitaryRecord environment c4 r4 u4 :=
    coreEquation (w := w) (width := width) (ctx := ctx)
      (services := services)
      role within sameWires false environment
  have e5 : HasUnitaryRecord environment c5 r5 u5 :=
    outputForwardEquation (w := w) (width := width) (ctx := ctx)
      (services := services)
      role within sameWires refs scratch environment
  have e6 : HasUnitaryRecord environment c6 r6 u6 :=
    unloadEquation (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch false environment
  have combined := sixEquation (ctx := ctx) (services := services)
      environment c1 c2 c3 c4 c5 c6
    r1 r2 r3 r4 r5 r6 u1 u2 u3 u4 u5 u6 e1 e2 e3 e4 e5 e6
  exact combined


private lemma completeBackwardEquation
    (environment : (StoredBits.model services).Environment) :
    HasUnitaryRecord environment
      (backward (services := services) role within sameWires refs scratch)
      (backwardRecord (services := services) role within sameWires refs scratch)
      (fun store => backwardOperator (services := services)
        role within sameWires refs scratch store environment.quantum) := by
  let c1 := unloadCode (services := services) role within sameWires refs scratch true
  let c2 := OutputCode.backward (services := services) role within sameWires refs scratch
  let c3 := coreCode (services := services) role within sameWires true
  let c4 := lengthCode (services := services) role within sameWires refs scratch true
  let c5 := FoldCode.backward (services := services) role within sameWires refs scratch
  let c6 := mainCode (services := services) role within sameWires refs scratch true
  let r1 : Store ctx → Store ctx × c1.Path :=
    sourceRecord (services := services) role within sameWires refs scratch true
      (UnloadSource.outputChunks within)
  let r2 : Store ctx → Store ctx × c2.Path :=
    OutputCode.backwardRecord (services := services) role within sameWires refs scratch
  let r3 : Store ctx → Store ctx × c3.Path :=
    coreRecord (services := services) role within sameWires true
  let r4 : Store ctx → Store ctx × c4.Path :=
    sourceRecord (services := services) role within sameWires refs scratch true
      (lengthChunks width (w + 1))
  let r5 : Store ctx → Store ctx × c5.Path :=
    FoldCode.backwardRecord (services := services) role within sameWires refs scratch
  let r6 : Store ctx → Store ctx × c6.Path :=
    sourceRecord (services := services) role within sameWires refs scratch true
      (Runtime.sourceLoadChunks within)
  let u1 : Store ctx → UnitaryOperator ctx.register := fun store =>
    sourceOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch true
      (UnloadSource.outputChunks within) store environment.quantum
  let u2 : Store ctx → UnitaryOperator ctx.register := fun store =>
    OutputCode.backwardOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch store environment.quantum
  let u3 : Store ctx → UnitaryOperator ctx.register := fun _ =>
    coreOperator (w := w) (width := width) (ctx := ctx) role within sameWires true
      environment.quantum
  let u4 : Store ctx → UnitaryOperator ctx.register := fun store =>
    lengthSourceOperator (w := w) (width := width) (ctx := ctx)
      (services := services) role within sameWires refs scratch true
      store environment.quantum
  let u5 : Store ctx → UnitaryOperator ctx.register := fun store =>
    FoldCode.backwardOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch store environment.quantum
  let u6 : Store ctx → UnitaryOperator ctx.register := fun store =>
    sourceOperator (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch true
      (Runtime.sourceLoadChunks within) store environment.quantum
  have e1 : HasUnitaryRecord environment c1 r1 u1 :=
    unloadEquation (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch true environment
  have e2 : HasUnitaryRecord environment c2 r2 u2 :=
    outputBackwardEquation (w := w) (width := width) (ctx := ctx)
      (services := services)
      role within sameWires refs scratch environment
  have e3 : HasUnitaryRecord environment c3 r3 u3 :=
    coreEquation (w := w) (width := width) (ctx := ctx)
      (services := services)
      role within sameWires true environment
  have e4 : HasUnitaryRecord environment c4 r4 u4 :=
    lengthEquation (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch true environment
  have e5 : HasUnitaryRecord environment c5 r5 u5 :=
    foldBackwardEquation (w := w) (width := width) (ctx := ctx)
      (services := services)
      role within sameWires refs scratch environment
  have e6 : HasUnitaryRecord environment c6 r6 u6 :=
    mainEquation (w := w) (width := width) (ctx := ctx) (services := services)
      role within sameWires refs scratch true environment
  have combined := sixEquation (ctx := ctx) (services := services)
      environment c1 c2 c3 c4 c5 c6
    r1 r2 r3 r4 r5 r6 u1 u2 u3 u4 u5 u6 e1 e2 e3 e4 e5 e6
  exact combined

/-- Complete actual six-stage forward CQ execution retains every original joint block. -/
lemma whole_forward_execute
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
  exact (completeForwardEquation (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch environment Reference state).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)

/-- Complete actual six-stage backward CQ execution retains every original joint block. -/
lemma whole_backward_execute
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
  exact (completeBackwardEquation (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires refs scratch environment Reference state).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)

end

end Inversion.Runtime.Whole

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
