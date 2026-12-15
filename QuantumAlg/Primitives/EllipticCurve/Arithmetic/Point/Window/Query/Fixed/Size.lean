/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Size
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Size
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.OneHot.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Size
import Lean.Elab.Tactic.Omega

/-! # The common fixed insertion charges both stored arms and every actual traversal -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution Execution.ClassicalWorkspace Gate.ClassicalMask

noncomputable section

private def unarySize (lowWidth : Nat) : Nat :=
  4 * (2 ^ lowWidth - 1) + 5 * lowWidth + 3

private def fixedPartSize (wordWidth lowWidth highRemaining height : Nat) : Nat :=
  3 + (9 + 2 * FixedLookup.halfStoredSize (highRemaining + lowWidth) wordWidth height) +
    (1 + (10 * wordWidth + 12) +
      (15 + 2 * FixedUnlookup.storedHalfSize wordWidth lowWidth highRemaining +
        3 * unarySize lowWidth))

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

private lemma restore_size_le :
    (restore (services := services) parameters bank wholeBank parityRoles parityDistinct).size ≤
      15 + 2 * FixedUnlookup.storedHalfSize wordWidth lowWidth highRemaining +
        3 * unarySize lowWidth := by
  unfold restore
  dsimp only
  rw [FixedUnlookup.restoration_size, UnaryFrame.program_size]
  have undo := parameters.frame.low.uncomputeProgram_size_le parameters.physical
  unfold unarySize
  omega

/-- The complete static size is independent of stored table values and all measured bits. -/
lemma size_le (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout) :
    (circuit (services := services) parameters bank wholeBank copies copiesDistinct
      parityRoles parityDistinct outputDistinct outputSeparate body).size ≤
      fixedPartSize wordWidth lowWidth highRemaining parameters.height + body.size := by
  have rest := restore_size_le (services := services) parameters bank wholeBank parityRoles
    parityDistinct
  have measured := (readout parameters outputDistinct outputSeparate).directReset_size
    (oracles := .empty) (services := services) (resultTarget parameters bank wholeBank)
    parameters.physical parameters.sameWires parameters.frame.result parameters.frame.resultDistinct
  unfold circuit load unlookup fixedPartSize
  rw [Circuit.circuit_seq_size, Circuit.circuit_seq_size, Circuit.circuit_seq_size,
    Circuit.circuit_unitary_size, FixedLookup.code_size,
    measured]
  omega

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
