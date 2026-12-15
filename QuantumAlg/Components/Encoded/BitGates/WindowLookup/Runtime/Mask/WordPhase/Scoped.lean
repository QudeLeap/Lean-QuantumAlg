/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Paid
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Restoration
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Instrument

/-! # One paid restoration scope around both halves of the original query -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase

open Execution ClassicalWorkspace Gate.ClassicalMask RuntimeParity.Word

noncomputable section

variable {extra : Nat} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum}
  {lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (frame : UnlookupFrame encoding (extra + 3) lowWidth highRemaining)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : OwnedTarget ctx (2 ^ lowWidth))
  (cells : Cells ctx (copyShapes (2 ^ lowWidth))) (distinct : cells.Distinct)
  (measured : CInputRef ctx (.bits (extra + 3))) (temporary : CWriteRef ctx .bit)
  (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) →
    CInputRef ctx (.unsignedWord (extra + 3)))

def innerBody {inner : RuntimeCtx .quantum}
    (scratch : Cells inner (Workspace.shapes extra)) (_ : scratch.Distinct)
    (lift : Transport ctx inner) (_ : scratch.TransportSeparated lift)
    (same : ctx.quantumWires = inner.quantumWires) (extension : WorkspacePrefix ctx inner) :
    Circuit (Model .empty services) inner inner :=
  prepared scratch lift measured
    (restoration (Workspace.regs scratch) lift frame physical
      (sameWires.trans (quantumLayout_wires_of_quantumWires same))
      (placement.underPrefix extension) cells distinct temporary table)

def scopedRestore : Circuit (Model .empty services) ctx ctx :=
  withCellsWithQuantumWires (model := Model .empty services) ctx (Workspace.shapes extra)
    (innerBody frame physical sameWires placement cells distinct measured temporary table)

variable (onto : Function.Surjective encoding.encode)
  (matching : ∀ index, (placement.layout.wire (placement.position index)).identity =
    (physical.toQuantum.wire (frame.lowWord.bit index).wire).identity)
  (environment : (Model .empty services).Environment)

include onto matching in
lemma restore_record :
    let prior := FixedUnlookup.restorationLaw (services := services) frame physical sameWires
      placement cells distinct measured temporary table
    let code := scopedRestore (services := services) frame physical sameWires placement cells
      distinct measured temporary table
    ∃ record : Store ctx → Store ctx × code.Path,
      (∀ store, (record store).1 = (prior.record store).1) ∧
      ∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (services.HiddenState × History)),
        Circuit.ExecutesStoreUnitaryRecord code record (prior.operator environment.quantum)
          environment Reference state := by
  intro prior code
  refine scoped_record environment (fun store => (prior.record store).1)
    (prior.operator environment.quantum) (Workspace.shapes extra)
    (innerBody frame physical sameWires placement cells distinct measured temporary table) ?_
  intro inner scratch unique lift separate same extension
  have fresh := Workspace.fresh scratch unique lift separate
  let after := restorationLaw (services := services) (Workspace.regs scratch) lift frame physical
    (sameWires.trans (quantumLayout_wires_of_quantumWires same))
    (placement.underPrefix extension) cells distinct temporary table
  exact prepared_projects scratch lift measured unique separate same prior after
    (restoration_carries (services := services) (Workspace.regs scratch) lift frame physical
      cells distinct temporary table sameWires same placement extension measured onto matching
      fresh) environment

def instrument : Instrument
    (scopedRestore frame physical sameWires placement cells distinct measured temporary table)
    Unit environment :=
  let actual := restore_record frame physical sameWires placement cells distinct measured
    temporary table onto matching environment
  let prior := FixedUnlookup.restorationLaw (services := services) frame physical sameWires
    placement cells distinct measured temporary table
  Instrument.ofUnitaryRecord _ environment (Classical.choose actual)
    (prior.operator environment.quantum) (Classical.choose_spec actual).2

include onto matching in
lemma instrument_store (store : Store ctx) :
    ((instrument frame physical sameWires placement cells distinct measured temporary table
      onto matching environment).record store ()).1 =
      ((FixedUnlookup.instrument frame physical sameWires placement cells distinct measured
        temporary table environment).record store ()).1 :=
  (Classical.choose_spec (restore_record frame physical sameWires placement cells distinct measured
    temporary table onto matching environment)).1 store

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase
