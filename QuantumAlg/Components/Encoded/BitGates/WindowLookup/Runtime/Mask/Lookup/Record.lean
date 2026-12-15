/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Half
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import Lean.Elab.Tactic.Omega

/-! # The actual two halves compose in the original top-selector order -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedLookup

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

private structure RecordedLookup (body : Circuit
    (Model (oracles := oracles) (services := services)) ctx ctx false) where
  record : Store ctx → Store ctx × body.Path
  operator : oracles.Interpretation → Store ctx → UnitaryOperator ctx.register
  executes : ∀ (environment : (Model (oracles := oracles) (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord body record (operator environment.quantum)
        environment Reference state

private def RecordedLookup.seq
    {first second : Circuit (Model (oracles := oracles) (services := services)) ctx ctx false}
    (head : RecordedLookup first) (tail : RecordedLookup second) :
    RecordedLookup (first.seq second) where
  record := Circuit.sequenceStoreRecord first second head.record tail.record
  operator := fun environment store =>
    tail.operator environment (head.record store).1 * head.operator environment store
  executes := fun environment Reference {_} _ state =>
    Circuit.execute_sequenceStoreUnitaryRecord
      first second head.record tail.record (head.operator environment.quantum)
      (tail.operator environment.quantum) environment (head.executes environment)
      (tail.executes environment) Reference state

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {addressWidth wordWidth : Nat}
  (source : CInputRef ctx (.fixedVector (2 ^ (addressWidth + 1)) (.unsignedWord wordWidth)))
  (frame : SelectorFrame encoding addressWidth) (target : LookupTarget frame wordWidth)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx wordWidth)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes wordWidth)) (distinct : cells.Distinct)
  (height : Nat)

private def flipProgram : UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout :=
  unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
    ((GateSpec.x (frame.stack ⟨0, by omega⟩)).program physical oracles)

private def flipRecord :
    RecordedLookup (oracles := oracles) (services := services)
      (flipTop frame physical sameWires) where
  record := fun store => (store, MaskPair.unitPath (flipProgram frame physical sameWires))
  operator := fun environment _ => (flipProgram frame physical sameWires).matrix environment
  executes := fun environment Reference {_} _ state =>
    MaskPair.unitary_execute environment (flipProgram frame physical sameWires) Reference state

private def selectedHalfRecord (top : Bool) :
    RecordedLookup (oracles := oracles) (services := services)
      (half source frame target physical sameWires placement cells distinct height top) where
  record := halfRecord source frame target physical sameWires placement cells distinct height top
  operator := halfOperator (services := services)
    source frame target physical sameWires placement cells distinct height top
  executes := half_execute source frame target physical sameWires placement cells distinct height
    top

private def fullRecord :
    RecordedLookup (oracles := oracles) (services := services)
      (code source frame target physical sameWires placement cells distinct height) :=
  (flipRecord frame physical sameWires).seq
    ((selectedHalfRecord source frame target physical sameWires placement cells distinct height
      false).seq
      ((flipRecord frame physical sameWires).seq
        (selectedHalfRecord source frame target physical sameWires placement cells distinct height
          true)))

/-- Every row and top selector records its actual old Store and path on the same run. -/
def record (store : Store ctx) :
    Store ctx × (code (oracles := oracles) (services := services)
      source frame target physical sameWires placement cells distinct height).Path :=
  (fullRecord (oracles := oracles) (services := services)
    source frame target physical sameWires placement cells distinct height).record store

/-- The complete native matrix keeps the original top, left, top, right multiplication order. -/
def operator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  (fullRecord (oracles := oracles) (services := services)
    source frame target physical sameWires placement cells distinct height).operator environment
      store

/-- Exact execution retains arbitrary caller Store, Reference and prior History blocks. -/
lemma execute_record
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord
      (code source frame target physical sameWires placement cells distinct height)
      (record source frame target physical sameWires placement cells distinct height)
      (operator (services := services) source frame target physical sameWires placement
        cells distinct height environment.quantum) environment Reference state :=
  (fullRecord (oracles := oracles) (services := services) source frame target physical sameWires
    placement cells distinct height).executes environment Reference state

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedLookup
