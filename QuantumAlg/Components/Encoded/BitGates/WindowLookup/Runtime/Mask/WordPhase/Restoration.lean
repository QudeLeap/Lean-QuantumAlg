/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Program
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Selector

/-! # Physical restoration using word parity on the original selector tree -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase

open Execution ClassicalWorkspace Gate.ClassicalMask RuntimeParity.Word
open FixedLookup (RecordedLookup)

noncomputable section

variable {extra : Nat} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {lowWidth highRemaining : Nat} {outer inner : RuntimeCtx .quantum}
  {services : ClassicalOracleModel} (regs : Registers extra inner) (lift : Transport outer inner)
  (frame : UnlookupFrame encoding (extra + 3) lowWidth highRemaining)
  (physical : QubitLayout encoding.width)
  (wires : physical.toQuantum.wires = inner.quantumLayout.wires)
  (placement : OwnedTarget inner (2 ^ lowWidth))
  (cells : Cells outer (copyShapes (2 ^ lowWidth))) (distinct : cells.Distinct)
  (temporary : CWriteRef outer .bit)
  (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) →
    CInputRef outer (.unsignedWord (extra + 3)))

private def leaf (top : Bool) (label : Fin (2 ^ highRemaining)) :
    Circuit (Model .empty services) inner inner false :=
  code regs lift physical wires placement cells distinct temporary (table top label)
    (frame.high.stack ⟨highRemaining, by omega⟩) frame.lowWord (frame.highStack_lowWord _) lowWidth

def half (top : Bool) : Circuit (Model .empty services) inner inner false :=
  frame.high.circuit physical wires
    (leaf regs lift frame physical wires placement cells distinct temporary table top)
    (SelectorTrie.full highRemaining)

private def flipTop : Circuit (Model .empty services) inner inner false :=
  SelectorFrame.placedCircuit physical wires
    ((GateSpec.x (frame.high.stack ⟨0, by omega⟩)).program physical .empty)

def halves : Circuit (Model .empty services) inner inner false :=
  (flipTop frame physical wires).seq
    ((half regs lift frame physical wires placement cells distinct temporary table false).seq
      ((flipTop frame physical wires).seq
        (half regs lift frame physical wires placement cells distinct temporary table true)))

/-- Prepare the unary word, restore both halves in their original order, then uncompute. -/
def restoration : Circuit (Model .empty services) inner inner false :=
  (SelectorFrame.placedCircuit physical wires (frame.low.program physical .empty)).seq
    ((halves regs lift frame physical wires placement cells distinct temporary table).seq
      (SelectorFrame.placedCircuit physical wires (frame.low.uncomputeProgram physical)))

private def leafLaw (top : Bool) (label : Fin (2 ^ highRemaining)) :
    RecordedLookup (oracles := .empty) (services := services)
      (leaf regs lift frame physical wires placement cells distinct temporary table top label) :=
  law regs lift physical wires placement cells distinct temporary (table top label)
    (frame.high.stack ⟨highRemaining, by omega⟩) frame.lowWord (frame.highStack_lowWord _) lowWidth

private def halfLaw (top : Bool) :
    RecordedLookup (oracles := .empty) (services := services)
      (half regs lift frame physical wires placement cells distinct temporary table top) :=
  selectorLaw physical wires frame.high _
    (leafLaw regs lift frame physical wires placement cells distinct temporary table top)

private def halvesLaw :
    RecordedLookup (oracles := .empty) (services := services)
      (halves regs lift frame physical wires placement cells distinct temporary table) :=
  let flip := FixedUnlookup.nativeLaw (services := services) physical wires
    ((GateSpec.x (frame.high.stack ⟨0, by omega⟩)).program physical .empty)
  flip.seq ((halfLaw regs lift frame physical wires placement cells distinct temporary table
    false).seq
    (flip.seq (halfLaw regs lift frame physical wires placement cells distinct temporary table
      true)))

def restorationLaw :
    RecordedLookup (oracles := .empty) (services := services)
      (restoration regs lift frame physical wires placement cells distinct temporary table) :=
  (FixedUnlookup.nativeLaw (services := services) physical wires
    (frame.low.program physical .empty)).seq
    ((halvesLaw regs lift frame physical wires placement cells distinct temporary table).seq
      (FixedUnlookup.nativeLaw (services := services) physical wires
        (frame.low.uncomputeProgram physical)))

variable (sameWires : physical.toQuantum.wires = outer.quantumLayout.wires)
  (same : outer.quantumWires = inner.quantumWires)
  (placed : OwnedTarget outer (2 ^ lowWidth)) (extension : WorkspacePrefix outer inner)
  (measured : CInputRef outer (.bits (extra + 3)))

private def previousLeaf (top : Bool) (label : Fin (2 ^ highRemaining)) :
    RecordedLookup (oracles := .empty) (services := services)
      (FixedUnlookup.leaf frame physical sameWires placed cells distinct measured temporary
        table top label) where
  record := FixedUnlookup.rowRecord frame physical sameWires placed cells distinct measured
    temporary table top label
  operator := fun env => FixedUnlookup.rowOperator (services := services) frame physical
    sameWires placed cells distinct measured temporary table top env label
  executes := fun environment Reference {_} _ state =>
    FixedPhaseRow.execute_record physical sameWires placed cells distinct measured temporary
      (table top label) (frame.high.stack ⟨highRemaining, by omega⟩) frame.lowWord
      (frame.highStack_lowWord _) lowWidth environment Reference state

variable (onto : Function.Surjective encoding.encode)
  (matching : ∀ index, (placed.layout.wire (placed.position index)).identity =
    (physical.toQuantum.wire (frame.lowWord.bit index).wire).identity)
  (fresh : regs.Fresh lift)

include onto matching fresh in
private lemma half_carries (top : Bool) :
    Carries same (regs.Agreement lift measured)
      (FixedUnlookup.halfLaw (services := services) frame physical sameWires placed cells
        distinct measured temporary table top)
      (halfLaw regs lift frame physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (placed.underPrefix extension) cells distinct temporary table top) := by
  refine selector_carries physical sameWires frame.high
    (previousLeaf (services := services) frame physical cells distinct temporary table
      sameWires placed measured top)
    (leafLaw regs lift frame physical _ (placed.underPrefix extension) cells distinct temporary
      table top) ?_
  intro label caller store agree
  refine ⟨?_, ?_⟩
  · exact law_agrees (services := services) regs lift physical _ (placed.underPrefix extension)
      cells distinct temporary (table top label) (frame.high.stack ⟨highRemaining, by omega⟩)
      frame.lowWord (frame.highStack_lowWord _) lowWidth sameWires placed agree fresh
  · exact law_operator (services := services) regs lift physical cells distinct temporary
      (table top label) (frame.high.stack ⟨highRemaining, by omega⟩) frame.lowWord
      (frame.highStack_lowWord _) lowWidth sameWires same placed extension agree fresh
      onto matching frame.low.targetDistinct le_rfl

include onto matching fresh in
/-- Both physical selectors preserve the relation between the complete stores and operators. -/
lemma restoration_carries :
    Carries same (regs.Agreement lift measured)
      (FixedUnlookup.restorationLaw (services := services) frame physical sameWires placed cells
        distinct measured temporary table)
      (restorationLaw regs lift frame physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (placed.underPrefix extension) cells distinct temporary table) := by
  have native := native_carries (services := services) physical sameWires same
    (regs.Agreement lift measured)
  have flip := native ((GateSpec.x (frame.high.stack ⟨0, by omega⟩)).program physical .empty)
  have selected := half_carries (services := services) regs lift frame physical cells distinct
    temporary table sameWires same placed extension measured onto matching fresh
  exact (native (frame.low.program physical .empty)).seq
    ((flip.seq ((selected false).seq (flip.seq (selected true)))).seq
      (native (frame.low.uncomputeProgram physical)))

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase
