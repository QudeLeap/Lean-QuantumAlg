/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.OriginalHalf
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Instrument
import Lean.Elab.Tactic.Omega

/-! # The original restoration action of the bounded measured feedback -/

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

private def originalRestorationAction (environment : OracleModel.empty.Interpretation)
    (store : Store ctx) : Store ctx × UnitaryOperator ctx.register :=
  let first := originalHalfAction (services := services) frame physical sameWires cells
    measured temporary table false environment store
  let last := originalHalfAction (services := services) frame physical sameWires cells
    measured temporary table true environment first.1
  let matrix (program : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum) :=
    (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires program).matrix environment
  let flip := matrix ((GateSpec.x (frame.high.stack ⟨0, by omega⟩)).program physical .empty)
  let prepare := matrix (frame.low.program physical .empty)
  let unprepare := matrix (frame.low.uncomputeProgram physical)
  (last.1, unprepare * (last.2 * flip * first.2 * flip) * prepare)

private lemma fixed_restoration_record_matches_original
    (onto : Function.Surjective encoding.encode)
    (matching : ∀ index, (placement.layout.wire (placement.position index)).identity =
      (physical.toQuantum.wire (frame.lowWord.bit index).wire).identity)
    (environment : OracleModel.empty.Interpretation) (store : Store ctx) :
    let actual := restorationLaw (services := services) frame physical sameWires placement cells
      distinct measured temporary table
    let original := originalRestorationAction (services := services) frame physical sameWires
      cells measured temporary table environment store
    (actual.record store).1 = original.1 ∧ actual.operator environment store = original.2 := by
  let first := originalHalfAction (services := services) frame physical sameWires cells measured
    temporary table false environment store
  have lower := fixed_half_matches_original (services := services) frame physical sameWires
    placement cells distinct measured temporary table onto matching false environment store
  have upper := fixed_half_matches_original (services := services) frame physical sameWires
    placement cells distinct measured temporary table onto matching true environment first.1
  dsimp only [restorationLaw, phaseLaw, nativeLaw, FixedLookup.RecordedLookup.seq, halfLaw,
    Circuit.sequenceStoreRecord, originalRestorationAction]
  rw [lower.1]
  exact ⟨upper.1, by rw [lower.2, upper.2]⟩

/-- The actual restoration instrument realizes the original Store and native unitary. -/
lemma fixed_restoration_matches_original (onto : Function.Surjective encoding.encode)
    (matching : ∀ index, (placement.layout.wire (placement.position index)).identity =
      (physical.toQuantum.wire (frame.lowWord.bit index).wire).identity)
    (environment : (Model (services := services)).Environment) (store : Store ctx) :
    let actual := instrument frame physical sameWires placement cells distinct measured
      temporary table environment
    let original := originalRestorationAction (services := services) frame physical sameWires
      cells measured temporary table environment.quantum store
    (actual.record store ()).1 = original.1 ∧
      actual.operator store () = (original.2 : HilbertOperator ctx.register) := by
  have proof := fixed_restoration_record_matches_original (services := services) frame physical
    sameWires placement cells distinct measured temporary table onto matching
    environment.quantum store
  exact ⟨proof.1, congrArg Subtype.val proof.2⟩

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedUnlookup
