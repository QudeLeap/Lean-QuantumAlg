/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime
import all QuantumAlg.Core.Execution.Owned.ClassicalInputs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Stored
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word
import all QuantumAlg.Components.QuditShift.Qubit
import all QuantumAlg.Components.QuditShift.Reset.Circuit
import all QuantumAlg.Core.Execution.QubitReadouts

/-! # Paid resampling and measured reuse of a complete physical window bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve

/- Each measurement writes the same sequentially reusable reset cell. -/
private lemma fullReset_qubit {ctx : RuntimeCtx .quantum} {count : Nat}
    (physical : QubitLayout count) (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (index : Fin ctx.systemCount) : (ctx.quantumLayout.wire index).dimension = 2 := by
  obtain ⟨original, rfl⟩ :=
    (positionsOfEqualWires physical.toQuantum ctx.quantumLayout same).surjective index
  exact congrArg QuantumWire.dimension
    ((wireAtCorrespondingPosition physical.toQuantum ctx.quantumLayout same original).trans
      (QubitLayout.toQuantum_wire physical original))

/-- Reset each original physical system with its actual MZ, result read and shift. -/
private def fullBankReset {ctx : RuntimeCtx .quantum} {count : Nat}
    (physical : QubitLayout count) (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (result : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel) :
    Circuit (StoredWordInput.model services) ctx ctx :=
  .embed (ContextEmbedding.identity ctx)
    (Circuit.forRange ctx.systemCount fun wire =>
      QuditShift.resetCircuit wire
        (QubitReadouts.outputAt _ (fullReset_qubit physical same wire) result)
        (QuditShift.qubitRealizations _ _ (fullReset_qubit physical same wire) .empty)
        BitWord.model services false)

private abbrev restartX {ctx : RuntimeCtx .quantum} {w : Nat}
    (raw : CWriteRef ctx (PointEquality.RawPointShape w)) :
    CInputRef ctx (.unsignedWord w) :=
  .first (.second (.storage raw.toCStorageRef))

private abbrev restartY {ctx : RuntimeCtx .quantum} {w : Nat}
    (raw : CWriteRef ctx (PointEquality.RawPointShape w)) :
    CInputRef ctx (.unsignedWord w) :=
  .second (.second (.storage raw.toCStorageRef))

/-- Draw a fresh paid offset into the retained cell, reset the bank, and load both coordinates. -/
private def restartSameBank {ctx : RuntimeCtx .quantum} {w scalarWidth : Nat}
    (bank : OwnedBank ctx) (physical : QubitLayout (encoding w).width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (positions : Fin (w + w) ↪ Fin bank.count)
    (placement : ∀ index,
      physical.toQuantum.wire ((Initialization.word w).bit index).wire =
        bank.layout.wire (positions index))
    (input : CInputRef ctx (Input.shape w scalarWidth))
    (raw : CWriteRef ctx (PointEquality.RawPointShape w))
    (resetResult : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel) :
    Circuit (StoredWordInput.model services) ctx ctx :=
  let draw := OffsetPoint.Runtime.into (model := StoredWordInput.model services) input raw
  let reset := fullBankReset physical same resetResult services
  let load := Initialization.Stored.code bank physical positions placement
    (restartX raw) (restartY raw) services
  draw.seq (reset.seq load)

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
