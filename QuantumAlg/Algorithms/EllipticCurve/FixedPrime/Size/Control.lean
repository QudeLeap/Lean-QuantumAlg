/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Owned
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Layer.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Swap.Window

/-! # Static size of the actual arithmetic control transfers -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Control

open Execution EncodedBit

private def transferWordLength (width : Nat) : Nat :=
  2 * (width + 1) + Word.OneDirtyLayout.gateCount (width + 1) + 1

private lemma transfer_program_sizes (capacity : Nat) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) :
    let length := transferWordLength width
    ((before capacity stream width bounded .temporary).size = 2 * (length + 1) + 1 ∧
      (after capacity stream width bounded .temporary).size = 2 * (length + 1) + 1) ∧
    ((before capacity stream width bounded .normal).size = 2 * length + 1 ∧
      (after capacity stream width bounded .normal).size = 2 * length + 1) := by
  have gates : (Window.Enable.gates capacity stream width bounded).length =
      transferWordLength width :=
    Window.Enable.toggleGates_length (Window.Enable.layout capacity stream width bounded)
  have prepared : (Window.Control.prepareGates capacity stream width bounded).length =
      transferWordLength width + 1 := by
    rw [Window.Control.prepareGates, List.length_append, List.length_singleton,
      List.length_reverse, gates, Nat.add_comm]
  have restored : (Window.Control.restoreGates capacity stream width bounded).length =
      transferWordLength width + 1 := by
    rw [Window.Control.restoreGates, List.length_append, List.length_singleton, gates]
  simp only [before, after, Window.Control.prepareProgram, Window.Control.restoreProgram,
    Window.Enable.program, Window.Enable.inverseProgram, GateSpec.gateSpec_programList_size,
    prepared, restored, List.length_reverse, gates, and_self]

private lemma placed_transfer_size (capacity : Nat) {ctx : RuntimeCtx .quantum}
    (placement : Placement capacity ctx)
    (word : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Window.encoding capacity).width).toQuantum) :
    (placed capacity placement word).size = 1 + word.size := by
  rw [placed, UnitaryCircuit.unitaryCircuit_placeAt_size]

private lemma controlled_transfer_body_size (capacity : Nat) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {allocation : Bool} (placement : Placement capacity ctx)
    (mode : Mode) (body : Circuit (model services) ctx ctx allocation) :
    (code capacity stream width bounded placement mode body).size =
      body.size + 4 * transferWordLength width +
        (match mode with | .temporary => 12 | .normal => 8) := by
  have sizes := transfer_program_sizes capacity stream width bounded
  cases mode with
  | temporary =>
    simp only [code, native, Circuit.circuit_seq_size, Circuit.circuit_unitary_size,
      placed_transfer_size, sizes.1.1, sizes.1.2]
    omega
  | normal =>
    simp only [code, native, Circuit.circuit_seq_size, Circuit.circuit_unitary_size,
      placed_transfer_size, sizes.2.1, sizes.2.2]
    omega

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Control

/-! # Static size of the actual measured arithmetic reset in the caller layout -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call

open Execution EncodedBit

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {capacity : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {allowAllocation : Bool}

/-- The measured numerator, outcome packing, correction arms, and caller embedding all count. -/
private lemma reset_static_size (layout : Layout encoding capacity ctx) :
    (reset (services := services) layout (allowAllocation := allowAllocation)).size =
      10 * capacity + 13 := by
  let word := layout.words .numerator
  let owned := layout.bank.placedWordTarget layout.physical word
    layout.resultPositions layout.resultPlacement
  have direct := layout.results.directReset_size (oracles := .empty) (services := services)
    owned layout.physical layout.sameWires word (wordDistinct layout .numerator)
  simp only [reset, Circuit.circuit_embed_size, Reset.Storage.ResultFrame.ownedReset]
  rw [show (layout.results.directReset (oracles := .empty) (services := services)
    (layout.bank.placedWordTarget layout.physical (layout.words .numerator)
      layout.resultPositions layout.resultPlacement)
    layout.physical layout.sameWires (layout.words .numerator)
      (wordDistinct layout .numerator)).size =
      10 * capacity + 12 from direct]
  omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call

/-! # Count every leaf and parallel node of the actual full-capacity three-layer swap -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Swap

open EncodedBit EncodedBit.WindowLookup

noncomputable section

private lemma cnot_layer_static_size {Data : Type} {encoding : BinaryLabelEncoding Data}
    (layer : CnotLayer encoding) (physical : QubitLayout encoding.width) (oracles : OracleModel) :
    (layer.program physical oracles).size = 2 * layer.edges.length + 2 := by
  rw [CnotLayer.program, GateSpec.parallelProgramList, UnitaryCircuit.nativeLayer_size,
    List.length_map, CnotLayer.gates, List.length_map]

private lemma window_swap_static_size (capacity : Nat) :
    (windowProgram capacity).size = 6 * capacity + 8 := by
  simp only [windowProgram, EncodedBit.Word.ParallelSwap.Frame.program,
    UnitaryCircuit.unitaryCircuit_seq_size, cnot_layer_static_size,
    EncodedBit.Word.ParallelSwap.Frame.layer_length]
  omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Swap
