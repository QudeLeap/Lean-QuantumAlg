/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Time
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Budget
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Resources.QuantumTime
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting.QuantumTime

/-! # Paid lookup copies and original measured feedback use the original quantum-time allowance -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution Execution.ClassicalWorkspace Gate.ClassicalMask

noncomputable section

private def loadTime (addressWidth height : Nat) : Nat :=
  2 + 10 * (2 ^ addressWidth - 1) + 2 * 2 ^ addressWidth * (2 * height + 1)

private def unlookupTime (highRemaining lowWidth : Nat) : Nat :=
  2 + (2 * (2 ^ lowWidth + lowWidth) + ((2 * lowWidth + 8) * 2 ^ (highRemaining + 1) - 8))

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {wordWidth lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wholeBank : parameters.physical.toQuantum.wires = bank.layout.wires)
  (copies : Cells ctx (copyShapes wordWidth)) (copiesDistinct : copies.Distinct)
  (parityRoles : ∀ index, (parameters.parity index).role = .workspace)
  (parityDistinct : Function.Injective (fun index => (parameters.parity index).key))
  (outputDistinct : Function.Injective (fun index => (parameters.output index).key))
  (outputSeparate : ∀ index, (parameters.output index).key ≠ parameters.mask.key)

private lemma unlookup_quantumTime_le
    (path : (unlookup (services := services) parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate).Path) :
    (unlookup (services := services) parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate).quantumTime path ≤ unlookupTime highRemaining lowWidth := by
  unfold unlookup at path ⊢
  obtain ⟨reset, restored⟩ := path
  rw [Circuit.quantumTime_seq]
  exact Nat.add_le_add
    ((readout parameters outputDistinct outputSeparate).directReset_quantumTime_le
      (resultTarget parameters bank wholeBank) _ _ _ _ reset)
    (FixedUnlookup.restoration_quantumTime_le _ _ _ _ _ _ _ _ _ restored)

/-- The body executes between the original native selector order and the original measured tail. -/
lemma quantumTime_le (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (path : (circuit (services := services) parameters bank wholeBank copies copiesDistinct
      parityRoles parityDistinct outputDistinct outputSeparate body).Path) :
    (circuit (services := services) parameters bank wholeBank copies copiesDistinct
      parityRoles parityDistinct outputDistinct outputSeparate body).quantumTime path ≤
        loadTime (highRemaining + lowWidth) parameters.height +
          (body.evaluatedEventDepth Resource.Event.quantumDuration + unlookupTime highRemaining
            lowWidth) := by
  let selection := parameters.frame.cycleTarget parameters.lookup parameters.outsideAddress
    parameters.outsideStack
  let selected := resultTarget parameters bank wholeBank
  let loader := load (services := services) parameters bank wholeBank copies copiesDistinct
  let tail := unlookup (services := services) parameters bank wholeBank parityRoles parityDistinct
    outputDistinct outputSeparate
  let first : Circuit (Model (services := services)) ctx ctx false := .unitary body
  have loading := FixedLookup.code_quantumTime_le (services := services) parameters.source
    parameters.lookup selection parameters.physical parameters.sameWires selected copies
      copiesDistinct
    parameters.height path.1
  have finish := unlookup_quantumTime_le (services := services)
    parameters bank wholeBank parityRoles
    parityDistinct outputDistinct outputSeparate path.2.2
  have native : first.quantumTime path.2.1 = body.evaluatedEventDepth
    Resource.Event.quantumDuration :=
    UnitaryCircuit.unitaryCircuit_quantumDuration_classical_context body BitWord.model services
  exact (Circuit.quantumTime_seq loader (first.seq tail) path.1 path.2).le.trans
    (Nat.add_le_add loading ((Circuit.quantumTime_seq first tail path.2.1 path.2.2).le.trans
      (Nat.add_le_add native.le finish)))

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
