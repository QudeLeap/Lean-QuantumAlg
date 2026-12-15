/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Runtime.Gates
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Native.Stored
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Support

/-!
# Actual runtime arithmetic children and complete paid correction records

These children instantiate the existing fixed hybrid correction with the
literal runtime product, its native adjoint, and all w+1 measured mask bits.
Every returned Store, old history, new chronological path and external
Reference remains in the complete CQ equality. Native arithmetic reads the
real quantum modulus bank; this module does not assert that an arbitrary
initial bank has been loaded or cleaned by the enclosing actual producer.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Runtime

noncomputable section

open Execution EncodedBit

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable (w : Nat) {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)

/-- The existing complete ambient wires interpret the actual fixed native save. -/
def saveChild (kind : Kind) : Circuit (Control.model services) ctx ctx true :=
  MeasuredUncompute.Recompute.Hybrid.Native.native (encoding := RuntimeBank.prefixEncoding w)
    (QubitLayout.canonical _) sameWires (saveProgram w kind)

/-- The fixed forward or fresh reverse quantum word, with no classical path reversal. -/
def phaseChild (kind : Kind) (backwards : Bool) : Circuit (Control.model services) ctx ctx true :=
  MeasuredUncompute.Recompute.Hybrid.Native.native (encoding := RuntimeBank.prefixEncoding w)
    (QubitLayout.canonical _) sameWires
    (if backwards then reverseProgram w kind else phaseProgram w kind)

def saveRecord (kind : Kind) :
    Store ctx → Store ctx × (saveChild (services := services) w sameWires kind).Path :=
  MeasuredUncompute.Recompute.Hybrid.nativeRecord (services := services)
    (allowAllocation := true) (StoredPhase.nativeAt (encoding := RuntimeBank.prefixEncoding w)
      (QubitLayout.canonical _) sameWires (saveProgram w kind))

def phaseChildRecord (kind : Kind) (backwards : Bool) :
    Store ctx → Store ctx × (phaseChild (services := services) w sameWires kind backwards).Path :=
  MeasuredUncompute.Recompute.Hybrid.nativeRecord (services := services)
    (allowAllocation := true) (StoredPhase.nativeAt (encoding := RuntimeBank.prefixEncoding w)
      (QubitLayout.canonical _) sameWires
      (if backwards then reverseProgram w kind else phaseProgram w kind))

def saveOperator (kind : Kind) (environment : (Control.model services).Environment) :
    Store ctx → UnitaryOperator ctx.register :=
  fun _ => (StoredPhase.nativeAt (encoding := RuntimeBank.prefixEncoding w)
    (QubitLayout.canonical _) sameWires (saveProgram w kind)).matrix environment.quantum

def phaseChildOperator (kind : Kind) (backwards : Bool)
    (environment : (Control.model services).Environment) :
    Store ctx → UnitaryOperator ctx.register :=
  fun _ => (StoredPhase.nativeAt (encoding := RuntimeBank.prefixEncoding w)
    (QubitLayout.canonical _) sameWires
    (if backwards then reverseProgram w kind else phaseProgram w kind)).matrix environment.quantum

lemma save_hasRecord (kind : Kind) (environment : (Control.model services).Environment) :
    MeasuredUncompute.Recompute.Hybrid.HasRecord (saveChild w sameWires kind)
      (saveRecord w sameWires kind) (saveOperator w sameWires kind environment) environment :=
  MeasuredUncompute.Recompute.Hybrid.native_hasRecord
    (services := services) (allowAllocation := true) _ environment

lemma phaseChild_hasRecord (kind : Kind) (backwards : Bool)
    (environment : (Control.model services).Environment) :
    MeasuredUncompute.Recompute.Hybrid.HasRecord (phaseChild w sameWires kind backwards)
      (phaseChildRecord w sameWires kind backwards)
      (phaseChildOperator w sameWires kind backwards environment) environment :=
  MeasuredUncompute.Recompute.Hybrid.native_hasRecord
    (services := services) (allowAllocation := true) _ environment

/-- Native arithmetic retains every structural classical input, not merely its numeric value. -/
lemma saveRecord_read (kind : Kind) (store : Store ctx) {shape : CShape}
    (input : CInputRef ctx shape) :
    (saveRecord (services := services) w sameWires kind store).1.read input =
      store.read input := rfl

lemma phaseChildRecord_read (kind : Kind) (backwards : Bool) (store : Store ctx)
    {shape : CShape} (input : CInputRef ctx shape) :
    (phaseChildRecord (services := services) w sameWires kind backwards store).1.read input =
      store.read input := rfl

variable (mask : CInputRef ctx (.bits (w + 1))) (scratch : CWriteRef ctx .bit)

/-- Both actual runtime quantum stages surround the original complete paid mask schedules. -/
def correction (kind : Kind) : Circuit (Control.model services) ctx ctx true :=
  MeasuredUncompute.Recompute.Hybrid.code (QubitLayout.canonical _) sameWires
    (word w .numerator) (control w kind) (word w .work1) (control_saved_ne w kind) mask scratch
    (phaseChild w sameWires kind false) (phaseChild w sameWires kind true)

/-- This family is fixed before any input property, environment, Reference or initial state. -/
def correctionRecord (kind : Kind) :
    Store ctx → Store ctx ×
      (correction (services := services) w sameWires mask scratch kind).Path :=
  MeasuredUncompute.Recompute.Hybrid.record (QubitLayout.canonical _) sameWires
    (word w .numerator) (control w kind) (word w .work1) (control_saved_ne w kind) mask scratch
    (phaseChild w sameWires kind false) (phaseChild w sameWires kind true)
    (phaseChildRecord w sameWires kind false) (phaseChildRecord w sameWires kind true)

def correctionOperator (kind : Kind) (environment : (Control.model services).Environment) :
    Store ctx → UnitaryOperator ctx.register :=
  MeasuredUncompute.Recompute.Hybrid.operator (QubitLayout.canonical _) sameWires
    (word w .numerator) (control w kind) (word w .work1) (control_saved_ne w kind) mask scratch
    (phaseChild w sameWires kind false) (phaseChild w sameWires kind true)
    (phaseChildRecord w sameWires kind false) (phaseChildRecord w sameWires kind true)
    (phaseChildOperator w sameWires kind false environment)
    (phaseChildOperator w sameWires kind true environment) environment

/-- Full CQ execution keeps every real mask copy, clear and new reverse-stage path. -/
lemma correction_hasRecord (kind : Kind) (separate : scratch.key ∉ mask.storageKeys)
    (environment : (Control.model services).Environment) :
    MeasuredUncompute.Recompute.Hybrid.HasRecord (correction w sameWires mask scratch kind)
      (correctionRecord w sameWires mask scratch kind)
      (correctionOperator w sameWires mask scratch kind environment) environment :=
  MeasuredUncompute.Recompute.Hybrid.code_hasRecord (QubitLayout.canonical _) sameWires
    (word w .numerator) (control w kind) (word w .work1) (control_saved_ne w kind) mask scratch
    (phaseChild w sameWires kind false) (phaseChild w sameWires kind true)
    (phaseChildRecord w sameWires kind false) (phaseChildRecord w sameWires kind true)
    (phaseChildOperator w sameWires kind false environment)
    (phaseChildOperator w sameWires kind true environment) environment separate
    (phaseChild_hasRecord w sameWires kind false environment)
    (phaseChild_hasRecord w sameWires kind true environment)

/-- Actual paid feedback preserves any complete original input outside its allocated scratch. -/
lemma correctionRecord_read (kind : Kind) (store : Store ctx) {shape : CShape}
    (input : CInputRef ctx shape) (separate : scratch.key ∉ input.storageKeys) :
    (correctionRecord (services := services) w sameWires mask scratch kind store).1.read input =
      store.read input := by
  have first := MeasuredUncompute.Recompute.Hybrid.Mask.phaseRecord_other
    (services := services) (QubitLayout.canonical _) sameWires (word w .numerator)
    mask scratch store input separate (allowAllocation := true)
  have last := MeasuredUncompute.Recompute.Hybrid.Mask.negativeRecord_other
    (services := services) (QubitLayout.canonical _) sameWires (control w kind)
    (word w .work1) (control_saved_ne w kind) mask scratch
    (MeasuredUncompute.Recompute.Hybrid.Mask.phaseRecord (services := services)
      (QubitLayout.canonical _) sameWires (word w .numerator) mask scratch store
      (allowAllocation := true)).1 input separate (allowAllocation := true)
  exact last.trans first

/-- These concrete save records supply every supported-input composition without a new premise. -/
lemma save_supported (kind : Kind) (allowed : Store ctx → Prop)
    (environment : (Control.model services).Environment) :
    Circuit.HasStoreUnitaryRecordOn allowed (saveChild w sameWires kind)
      (saveRecord w sameWires kind) (saveOperator w sameWires kind environment) environment := by
  intro Reference History historyFinite state _supported
  exact save_hasRecord w sameWires kind environment Reference state

/-- The full runtime phase record consumes the same support; quantum cleanliness is not assumed. -/
lemma correction_supported (kind : Kind) (allowed : Store ctx → Prop)
    (separate : scratch.key ∉ mask.storageKeys)
    (environment : (Control.model services).Environment) :
    Circuit.HasStoreUnitaryRecordOn allowed (correction w sameWires mask scratch kind)
      (correctionRecord w sameWires mask scratch kind)
      (correctionOperator w sameWires mask scratch kind environment) environment := by
  intro Reference History historyFinite state _supported
  exact correction_hasRecord w sameWires mask scratch kind separate environment Reference state

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Runtime
