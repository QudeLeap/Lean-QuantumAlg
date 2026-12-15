/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Runtime.Execution

/-!
# The original physical arguments of one complete runtime call

This record packages only the original placements, references and static
window parameters. Its programs and chronological records are the existing
call. It contains no arithmetic value, execution certificate or state witness.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Runtime

noncomputable section

open Execution EncodedBit

/-- The original physical call parameters, independent of arithmetic and execution support. -/
structure Parameters (w : Nat) (ctx : RuntimeCtx .quantum) where
  sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires
  bank : OwnedBank ctx
  positions : Fin (w + 1) ↪ Fin bank.count
  placement : ∀ index,
    (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wire
        ((word w .numerator).bit index).wire = bank.layout.wire (positions index)
  results : Reset.Storage.ResultFrame ctx (w + 1)
  scratch : CWriteRef ctx .bit
  source : CInputRef ctx (.unsignedWord (w + 1))
  stream : Fin 2
  width : Nat
  widthBound : width ≤ 15

namespace Parameters

variable {w : Nat} {ctx : RuntimeCtx .quantum} (physical : Parameters w ctx)
  {services : ClassicalOracleModel}

/-- The unchanged actual common-call layout. -/
def frame : Layout (RuntimeBank.prefixEncoding w) (w + 1) ctx :=
  layout w physical.sameWires physical.bank physical.positions physical.placement
    physical.results physical.scratch

/-- The unchanged actual arithmetic children on the original input reference. -/
def backend : FixedChildren ctx services :=
  children w physical.sameWires physical.source

/-- The same original chronological EEA family for all roles and control modes. -/
abbrev Records : Type :=
  BankRecords (services := services) w physical.sameWires physical.source
    physical.stream physical.width physical.widthBound

/-- The actual prefix record, including the Store passed from normal EEA to save. -/
def beforeRecord (records : physical.Records (services := services)) (kind : Kind) :=
  Call.Record.before physical.frame physical.backend physical.stream physical.width
    physical.widthBound (records .normal false .temporary)
    (saveRecord w physical.sameWires) kind

/-- The actual suffix record retains the original fresh backward, phase and final swap. -/
def tailRecord (records : physical.Records (services := services)) (kind : Kind) :=
  Call.Record.tail physical.frame physical.backend physical.stream physical.width
    physical.widthBound (records .reuse false .normal) (records .reuse true)
    (correctionRecord w physical.sameWires (.storage physical.results.mask.toCStorageRef)
      physical.scratch)
    (MeasuredUncompute.Recompute.Hybrid.nativeRecord
      (services := services) (allowAllocation := true)
      (Control.placed (w + 1) physical.frame.window (Swap.windowProgram (w + 1)))) kind

variable (value : Fin (2 ^ (w + 1))) (nontrivial : 1 < value.val)
  (environment : (Control.model services).Environment)

/-- The original bank operator enclosed by its actual control transfers. -/
def eeaOperator (role : Inversion.Runtime.FoldPlacement.Role) (backwards : Bool)
    (mode : Control.Mode) : Store ctx → UnitaryOperator ctx.register :=
  Control.operator (w + 1) physical.stream physical.width physical.widthBound
    physical.frame.window mode
    (fun _ => Inversion.Runtime.Whole.Scope.bankExpected physical.sameWires role backwards
      value nontrivial environment.quantum) environment

/-- The prefix operator from the complete actual CQ composition theorem. -/
def beforeOperator (records : physical.Records (services := services)) (kind : Kind) :=
  Call.Record.beforeOperator physical.frame physical.backend
    physical.stream physical.width physical.widthBound (records .normal false .temporary)
    (physical.eeaOperator value nontrivial environment .normal false .temporary)
    (saveOperator w physical.sameWires · environment) kind

/-- The suffix operator from the same complete actual CQ composition theorem. -/
def tailOperator (records : physical.Records (services := services)) (kind : Kind) :=
  Call.Record.tailOperator physical.frame physical.backend
    physical.stream physical.width physical.widthBound
    (records .reuse false .normal) (records .reuse true)
    (correctionRecord w physical.sameWires (.storage physical.results.mask.toCStorageRef)
      physical.scratch)
    (physical.eeaOperator value nontrivial environment .reuse false .normal)
    (physical.eeaOperator value nontrivial environment .reuse true)
    (fun arithmetic => correctionOperator w physical.sameWires
      (.storage physical.results.mask.toCStorageRef) physical.scratch arithmetic environment)
    (fun _ => (Control.placed (w + 1) physical.frame.window
      (Swap.windowProgram (w + 1))).matrix environment.quantum) kind

end Parameters

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Runtime
