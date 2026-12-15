/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.PhaseRow.Record
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Record
import Lean.Elab.Tactic.Omega

/-! # Complete fixed restoration records on the original low and high physical wires -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedUnlookup

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {resultWidth lowWidth highRemaining : Nat}
  (frame : UnlookupFrame encoding resultWidth lowWidth highRemaining)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx (2 ^ lowWidth))
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes (2 ^ lowWidth))) (distinct : cells.Distinct)
  (measured : CInputRef ctx (.bits resultWidth)) (temporary : CWriteRef ctx .bit)
  (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) →
    CInputRef ctx (.unsignedWord resultWidth))

private def rowRecord (top : Bool) (label : Fin (2 ^ highRemaining)) (store : Store ctx) :
    Store ctx × (leaf (services := services) frame physical sameWires placement cells distinct
      measured temporary table top label).Path :=
  FixedPhaseRow.record physical sameWires placement cells distinct measured temporary
    (table top label)
    (frame.high.stack ⟨highRemaining, by omega⟩) frame.lowWord (frame.highStack_lowWord _)
      lowWidth store

private def rowOperator (top : Bool) (environment : OracleModel.empty.Interpretation)
    (label : Fin (2 ^ highRemaining)) (store : Store ctx) : UnitaryOperator ctx.register :=
  FixedPhaseRow.operator (services := services) physical sameWires placement cells distinct measured
    temporary (table top label) (frame.high.stack ⟨highRemaining, by omega⟩) frame.lowWord
    (frame.highStack_lowWord _) lowWidth environment store

private def halfRecord (top : Bool) (store : Store ctx) :
    Store ctx × (half (services := services) frame physical sameWires placement cells distinct
      measured temporary table top).Path :=
  frame.high.circuitAtRecord physical sameWires
    (leaf (services := services) frame physical sameWires placement cells distinct measured
      temporary table top)
    (rowRecord frame physical sameWires placement cells distinct measured temporary table top)
    (SelectorTrie.full highRemaining) 0 (by omega) 0 (by omega) store

private def halfOperator (top : Bool) (environment : OracleModel.empty.Interpretation)
    (store : Store ctx) : UnitaryOperator ctx.register :=
  frame.high.circuitAtOperator physical sameWires
    (leaf (services := services) frame physical sameWires placement cells distinct measured
      temporary table top)
    (rowRecord frame physical sameWires placement cells distinct measured temporary table top)
    (rowOperator (services := services) frame physical sameWires placement cells distinct measured
      temporary table top environment) environment
    (SelectorTrie.full highRemaining) 0 (by omega) 0 (by omega) store

private def halfLaw (top : Bool) :
    FixedLookup.RecordedLookup (oracles := .empty) (services := services)
      (half frame physical sameWires placement cells distinct measured temporary table top) where
  record := halfRecord frame physical sameWires placement cells distinct measured temporary table
    top
  operator := halfOperator (services := services) frame physical sameWires placement cells distinct
    measured temporary table top
  executes := fun environment Reference {_} _ state =>
    frame.high.circuitAt_execute physical sameWires
      (leaf (services := services) frame physical sameWires placement cells distinct measured
        temporary table top)
      (rowRecord frame physical sameWires placement cells distinct measured temporary table top)
      (rowOperator (services := services) frame physical sameWires placement cells distinct measured
        temporary table top environment.quantum) environment
      (fun label Ref {_} _ previous => FixedPhaseRow.execute_record physical sameWires placement
        cells distinct measured temporary (table top label)
        (frame.high.stack ⟨highRemaining, by omega⟩) frame.lowWord (frame.highStack_lowWord _)
        lowWidth environment Ref previous)
      (SelectorTrie.full highRemaining) 0 (by omega) 0 (by omega) Reference state

private def nativeLaw (native : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum) :
    FixedLookup.RecordedLookup (oracles := .empty) (services := services)
      (SelectorFrame.placedCircuit physical sameWires native) where
  record := fun store => (store, MaskPair.unitPath (unitaryOfEqualWires _ _ sameWires native))
  operator := fun environment _ => (unitaryOfEqualWires _ _ sameWires native).matrix environment
  executes := fun environment Reference {_} _ state =>
    MaskPair.unitary_execute environment (unitaryOfEqualWires _ _ sameWires native) Reference state

private def phaseLaw :
    FixedLookup.RecordedLookup (oracles := .empty) (services := services)
      (phase frame physical sameWires placement cells distinct measured temporary table) :=
  let flip := nativeLaw (services := services) physical sameWires
    ((GateSpec.x (frame.high.stack ⟨0, by omega⟩)).program physical .empty)
  flip.seq ((halfLaw frame physical sameWires placement cells distinct measured temporary table
    false).seq
    (flip.seq (halfLaw frame physical sameWires placement cells distinct measured temporary table
      true)))

private def restorationLaw :
    FixedLookup.RecordedLookup (oracles := .empty) (services := services)
      (restoration frame physical sameWires placement cells distinct measured temporary table) :=
  (nativeLaw (services := services) physical sameWires (frame.low.program physical .empty)).seq
    ((phaseLaw frame physical sameWires placement cells distinct measured temporary table).seq
      (nativeLaw (services := services) physical sameWires (frame.low.uncomputeProgram physical)))

/-- The original real Store, full reference and exact chronological history survive the switch. -/
lemma restoration_execute
    (environment : (Model (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    let law := restorationLaw (services := services) frame physical sameWires placement cells
      distinct
      measured temporary table
    Circuit.ExecutesStoreUnitaryRecord
      (restoration frame physical sameWires placement cells distinct measured temporary table)
      law.record (law.operator environment.quantum) environment Reference state :=
  (restorationLaw (services := services) frame physical sameWires placement cells distinct measured
    temporary table).executes environment Reference state

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedUnlookup
