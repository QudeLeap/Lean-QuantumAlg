/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Native.Record.Conditional
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Native.Resources

/-!
# Complete execution and exact resources on one native record

The three properties refer to the same circuit and the same actual path. The
execution equation retains the full joint state; the ordered events and the
depth evaluated at arbitrary event durations describe that identical path.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime

noncomputable section

open Execution EncodedBit

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- Three exact properties of a single existing circuit and its complete recorded path. -/
structure NativeRecordResources (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (code : Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false)
    (word : Store ctx → List (GateSpec encoding)) (record : Store ctx → code.Path) : Prop where
  execution : NativeRecord physical sameWires code word record
  events : ∀ store, code.eventTrace (record store) =
    (native physical sameWires (word store)).eventTrace operations services
  depth : ∀ (duration : Resource.Event
      (.quantum AlgorithmGate.model oracles operations services) → Nat) store,
    DepthExpr.depthEval duration (code.eventDepth (record store)) =
      DepthExpr.depthEval duration
        ((native physical sameWires (word store)).eventDepth operations services)

/-- Literal identity retains its unique path and has empty native events and depth. -/
lemma nativeRecordResources_id (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) :
    NativeRecordResources (oracles := oracles) (operations := operations) (services := services)
      physical sameWires
      (Circuit.id (model := .quantum AlgorithmGate.model oracles operations services)
        (allowAllocation := false) ctx) (fun _ => []) (fun _ => ()) where
  execution := nativeRecord_id physical sameWires
  events _ := rfl
  depth _ _ := rfl

/-- A stored native word has its actual unitary path, event order and dependency expression. -/
lemma nativeRecordResources_fixed (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (gates : List (GateSpec encoding)) :
    NativeRecordResources (oracles := oracles) (operations := operations) (services := services)
      physical sameWires (.unitary (native physical sameWires gates))
      (fun _ => gates) (fun _ => ()) where
  execution := by
    intro environment reference history _ initial
    exact (Circuit.execute_unitary environment initial (native physical sameWires gates)).trans
      (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _)
  events _ := rfl
  depth _ _ := rfl

/-- One real stored bit determines all three properties of the same fixed native arm. -/
lemma nativeRecordResources_bit {width : Nat} (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin width)
    (whenTrue whenFalse : List (GateSpec encoding)) :
    NativeRecordResources (oracles := oracles) (operations := operations) (services := services)
      physical sameWires (bitChoice physical sameWires source index whenTrue whenFalse)
      (fun store => if (storedWord source store).getLsbD index.val then whenTrue else whenFalse)
      (fun store => (bitRecord physical sameWires source index whenTrue whenFalse store).2) where
  execution := nativeRecord_bit physical sameWires source index whenTrue whenFalse
  events store := bitChoice_trace physical sameWires source index whenTrue whenFalse store
  depth duration store := congrArg (DepthExpr.depthEval duration)
    (bitChoice_depth physical sameWires source index whenTrue whenFalse store)

/-- Chronological composition retains both paths and concatenates exactly their native events. -/
lemma nativeRecordResources_seq (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (first second : Circuit (.quantum AlgorithmGate.model oracles operations services)
      ctx ctx false) (firstWord secondWord : Store ctx → List (GateSpec encoding))
    (firstRecord : Store ctx → first.Path) (secondRecord : Store ctx → second.Path)
    (firstActual : NativeRecordResources physical sameWires first firstWord firstRecord)
    (secondActual : NativeRecordResources physical sameWires second secondWord secondRecord) :
    NativeRecordResources physical sameWires (first.seq second)
      (fun store => firstWord store ++ secondWord store)
      (fun store => (firstRecord store, secondRecord store)) where
  execution := nativeRecord_seq physical sameWires first second firstWord secondWord
    firstRecord secondRecord firstActual.execution secondActual.execution
  events store := by
    change first.eventTrace (firstRecord store) ++ second.eventTrace (secondRecord store) = _
    rw [firstActual.events, secondActual.events]
    exact (native_append_eventTrace physical sameWires operations services _ _).symm
  depth duration store := by
    change DepthExpr.depthEval duration (first.eventDepth (firstRecord store)) +
      DepthExpr.depthEval duration (second.eventDepth (secondRecord store)) = _
    rw [firstActual.depth, secondActual.depth]
    exact (native_append_depthEval physical sameWires operations services duration _ _).symm

/-- The real zero-test result selects one fixed arm and keeps that same arm's full resource trace.
-/
lemma nativeRecordResources_ifBit (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (input : CInputRef ctx .bit)
    (whenTrue whenFalse : Circuit (.quantum AlgorithmGate.model oracles operations services)
      ctx ctx false) (trueWord falseWord : Store ctx → List (GateSpec encoding))
    (trueRecord : Store ctx → whenTrue.Path) (falseRecord : Store ctx → whenFalse.Path)
    (trueActual : NativeRecordResources physical sameWires whenTrue trueWord trueRecord)
    (falseActual : NativeRecordResources physical sameWires whenFalse falseWord falseRecord) :
    NativeRecordResources physical sameWires (.ifBit input whenTrue whenFalse)
      (fun store => if (store.read input).toBool then trueWord store else falseWord store)
      (fun store => if (store.read input).toBool then Sum.inl (trueRecord store)
        else Sum.inr (falseRecord store)) where
  execution := nativeRecord_ifBit physical sameWires input whenTrue whenFalse trueWord falseWord
    trueRecord falseRecord trueActual.execution falseActual.execution
  events store := by
    by_cases chosen : (store.read input).toBool = true
    · simpa only [Circuit.eventTrace, ite_eq_left chosen] using trueActual.events store
    · simpa only [Circuit.eventTrace, ite_eq_right chosen] using falseActual.events store
  depth duration store := by
    by_cases chosen : (store.read input).toBool = true
    · simpa only [Circuit.eventDepth, ite_eq_left chosen] using trueActual.depth duration store
    · simpa only [Circuit.eventDepth, ite_eq_right chosen] using falseActual.depth duration store

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime
