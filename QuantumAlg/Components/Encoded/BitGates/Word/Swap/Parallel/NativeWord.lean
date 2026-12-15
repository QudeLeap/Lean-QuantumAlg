/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.UnitaryCircuit.Layer.Native.Word
import all QuantumAlg.Components.Encoded.BitGates.Word.Swap.Parallel
import all QuantumAlg.Components.Encoded.BitGates.Parallel
import all QuantumAlg.Components.Encoded.BitGates.BinaryLabelEncoding
import all QuantumAlg.Components.Encoded.BitGates.QubitPrimitive

/-!
# Complete physical native words for the original parallel swap

The formula retains the literal CNOT token and both ordered physical arguments
for every position in all three original parallel layers. It applies across
encoded data types and full ambient widths, without enumerating a concrete word.
-/

namespace QuantumAlg.EncodedBit.Word.ParallelSwap

noncomputable section

open WindowLookup

private lemma cnot_nativeInstruction {Data : Type} {encoding : BinaryLabelEncoding Data}
    (physical : QubitLayout encoding.width) (oracles : OracleModel)
    (control target : EncodedBit encoding) (different : control.wire ≠ target.wire) :
    (UnitaryLeaf.gate (oracles := oracles)
      (GateSpec.nativeApplication physical (.cnot control target different))).nativeInstruction =
        .inl (AlgorithmGate.Token.cnot,
          [physical.physical_idx control.wire, physical.physical_idx target.wire]) := rfl

private lemma layer_nativeWord {Data : Type} {encoding : BinaryLabelEncoding Data}
    (layer : CnotLayer encoding) (physical : QubitLayout encoding.width) (oracles : OracleModel) :
    (layer.program physical oracles).nativeWord = layer.edges.map fun edge =>
      .inl (AlgorithmGate.Token.cnot,
        [physical.physical_idx edge.control.wire, physical.physical_idx edge.target.wire]) := by
  rw [CnotLayer.program, GateSpec.parallelProgramList, UnitaryCircuit.nativeLayer_nativeWord]
  simp only [CnotLayer.gates, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro edge _
  exact cnot_nativeInstruction physical oracles edge.control edge.target edge.different

namespace Frame

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}

/-- Lift the same two physical words to the original prefix of an existing complete product bank. -/
def appendRight {Extra : Type} (frame : Frame encoding width)
    (extra : BinaryLabelEncoding Extra) : Frame (.prod encoding extra) width where
  left := ⟨fun index => BinaryLabelEncoding.prodLeftBit encoding extra (frame.left.bit index)⟩
  right := ⟨fun index => BinaryLabelEncoding.prodLeftBit encoding extra (frame.right.bit index)⟩
  leftDistinct := by
    intro first second same
    apply frame.leftDistinct
    apply Fin.ext
    exact congrArg (fun wire : Fin (encoding.width + extra.width) => wire.val) same
  rightDistinct := by
    intro first second same
    apply frame.rightDistinct
    apply Fin.ext
    exact congrArg (fun wire : Fin (encoding.width + extra.width) => wire.val) same
  cross := fun first second => GateSpec.prodLeftWire_ne extra (frame.cross first second)

lemma appendRight_reverse {Extra : Type} (frame : Frame encoding width)
    (extra : BinaryLabelEncoding Extra) :
    (frame.appendRight extra).reverse = frame.reverse.appendRight extra := rfl

/-- The actual lifted first CNOT layer preserves the complete retained bank. -/
lemma appendRight_forward {Extra : Type} (frame : Frame encoding width)
    (extra : BinaryLabelEncoding Extra) (state : Data × Extra) :
    (frame.appendRight extra).forward state = (frame.forward state.1, state.2) := by
  have gates : xorIntoGates (frame.appendRight extra).left (frame.appendRight extra).right
      (fun index => (frame.appendRight extra).cross index index) =
      (xorIntoGates frame.left frame.right (fun index => frame.cross index index)).map
        (GateSpec.prodLeft extra) := by
    simp only [xorIntoGates, List.map_ofFn, Function.comp_def, appendRight, GateSpec.prodLeft]
  unfold forward xorIntoStep
  rw [gates, GateSpec.stepList_prodLeft]

/-- Actual three-layer execution acts on the point prefix and retains every extra value. -/
lemma appendRight_step {Extra : Type} (frame : Frame encoding width)
    (extra : BinaryLabelEncoding Extra) (state : Data × Extra) :
    (frame.appendRight extra).step state = (frame.step state.1, state.2) := by
  change (frame.appendRight extra).forward
    ((frame.reverse.appendRight extra).forward ((frame.appendRight extra).forward state)) = _
  rw [appendRight_forward, appendRight_forward, appendRight_forward]
  rfl

/-- One original parallel layer's full tokens and control/target ordered physical arguments. -/
def footprint (physical : QubitLayout encoding.width) (oracles : OracleModel)
    (left right : EncodedBit.Word encoding width) :
    List (NativeInstruction AlgorithmGate.model oracles) :=
  List.ofFn fun index => .inl (AlgorithmGate.Token.cnot,
    [physical.physical_idx (left.bit index).wire, physical.physical_idx (right.bit index).wire])

lemma program_nativeWord (frame : Frame encoding width)
    (physical : QubitLayout encoding.width) (oracles : OracleModel) :
    (frame.program physical oracles).nativeWord =
      footprint physical oracles frame.left frame.right ++
        (footprint physical oracles frame.right frame.left ++
          footprint physical oracles frame.left frame.right) := by
  change (frame.layer.program physical oracles).nativeWord ++
    ((frame.reverse.layer.program physical oracles).nativeWord ++
      (frame.layer.program physical oracles).nativeWord) = _
  simp only [layer_nativeWord]
  simp only [Frame.layer, List.map_ofFn, Function.comp_def, Frame.edge, Frame.reverse, footprint]

/-- Equal full physical CNOT arguments give equal complete words across distinct ambient data. -/
lemma program_nativeWord_eq_of_physical
    {Other : Type} {other : BinaryLabelEncoding Other}
    (first : Frame encoding width) (second : Frame other width)
    (physical : QubitLayout encoding.width) (otherPhysical : QubitLayout other.width)
    (oracles : OracleModel)
    (left : ∀ index, physical.physical_idx (first.left.bit index).wire =
      otherPhysical.physical_idx (second.left.bit index).wire)
    (right : ∀ index, physical.physical_idx (first.right.bit index).wire =
      otherPhysical.physical_idx (second.right.bit index).wire) :
    (first.program physical oracles).nativeWord =
      (second.program otherPhysical oracles).nativeWord := by
  rw [program_nativeWord, program_nativeWord]
  have forward : footprint physical oracles first.left first.right =
      footprint otherPhysical oracles second.left second.right := by
    apply congrArg List.ofFn
    funext index
    simp only [left index, right index]
  have backward : footprint physical oracles first.right first.left =
      footprint otherPhysical oracles second.right second.left := by
    apply congrArg List.ofFn
    funext index
    simp only [right index, left index]
  rw [forward, backward]

/-- Appending an actual retained bank preserves every original full token and physical argument. -/
lemma appendRight_program_nativeWord {Extra : Type} (frame : Frame encoding width)
    (extra : BinaryLabelEncoding Extra) (oracles : OracleModel) :
    ((frame.appendRight extra).program (QubitLayout.canonical _) oracles).nativeWord =
      (frame.program (QubitLayout.canonical _) oracles).nativeWord := by
  apply program_nativeWord_eq_of_physical
  · intro index
    rfl
  · intro index
    rfl

end Frame

end

end QuantumAlg.EncodedBit.Word.ParallelSwap
