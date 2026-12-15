/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Preparation
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Controlled.Resources
import all QuantumAlg.Primitives.MeasuredUncompute.Native.EEAFrame
import all QuantumAlg.Primitives.MeasuredUncompute.Native.ReusedEEA
import all QuantumAlg.Primitives.MeasuredUncompute.Native.Product.Frame
import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Runtime
import all QuantumAlg.Primitives.MeasuredUncompute.Frame.Swap
import all QuantumAlg.Primitives.MeasuredUncompute.Frame.Swap.Parallel
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Inverse.Runtime.Frame
import all QuantumAlg.Primitives.MAU.Multiplication.VariableGidney.Endpoint.Size
import all QuantumAlg.Components.Encoded.BitGates.Word.BasisLoad.Size
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Execution.Preparation.Loaded
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-! # Stored sizes of common components in the measured arithmetic programs -/

namespace QuantumAlg.MeasuredUncompute

open Execution MAU.Inversion.SharedEEA

noncomputable section

/-- Both actual layout placements add a constructor beneath execution. -/
lemma NumeratorRuntime.code_size (width : Nat)
    (body : UnitaryCircuit AlgorithmGate.model .empty (InverseRuntimeFrame.source width))
    (allowAllocation : Bool := true) :
    (NumeratorRuntime.code width body allowAllocation).size = 3 + body.size := by
  have moved : (InverseRuntimeFrame.program width body).size = 1 + body.size := by
    unfold InverseRuntimeFrame.program
    exact UnitaryCircuit.unitaryCircuit_placeAt_size _ _ _ _ _
  have placed : (NumeratorRuntime.program width body).size =
      1 + (InverseRuntimeFrame.program width body).size := by
    unfold NumeratorRuntime.program
    exact unitaryOfEqualWires_size _ _ _ _
  change 1 + (NumeratorRuntime.program width body).size = _
  rw [placed, moved]
  omega

/-- The fixed seed loader includes the actual allocation and physical placement. -/
lemma InPlacePreparation.circuit_size_le (modulus : Nat) :
    (InPlacePreparation.circuit modulus).size ≤
      2 * InputPreparation.auxiliaryWidth modulus.size + 5 := by
  let word := EncodedBit.Word.BasisLoad.program (InputPreparation.auxiliaryQubitLayout modulus.size)
    .empty (InPlacePreparation.loadConstant modulus)
  have body : word.size ≤ 2 * InputPreparation.auxiliaryWidth modulus.size + 1 :=
    EncodedBit.Word.BasisLoad.program_size_le (InputPreparation.auxiliaryQubitLayout modulus.size)
      .empty (InPlacePreparation.loadConstant modulus)
  have placed : (InPlacePreparation.loadProgram modulus).size = 1 + word.size := by
    unfold InPlacePreparation.loadProgram PreparationLoaded.program
    exact UnitaryCircuit.unitaryCircuit_placeAt_size _ _ _ _ _
  change 1 + 1 + (1 + (InPlacePreparation.loadProgram modulus).size) ≤ _
  rw [placed]
  omega

private lemma swapWord_size (width count : Nat) (bounded : count ≤ width) :
    (FrameSwapParallel.word width count bounded).size = 6 * count + 1 := by
  induction count with
  | zero => rfl
  | succ count ih =>
      change 1 + (FrameSwapParallel.word width count (Nat.le_of_succ_le bounded)).size + 5 =
        6 * (count + 1) + 1
      rw [ih]
      omega

/-- Charge all parallel children and the complete-frame embedding in the actual swap. -/
lemma FrameSwap.program_size (width : Nat) : (FrameSwap.program width).size = 6 * width + 2 := by
  change 1 + (FrameSwapParallel.word width width le_rfl).size = _
  rw [swapWord_size]
  omega

private lemma rawProduct_size_le (width : Nat) (modulus : Fin (2 ^ width + 1)) :
    (NativeProductFrame.body width modulus).size ≤
      2 + width * (2 * MAU.Multiplication.VariableGidney.stageEventBound width + 2) := by
  have word := MAU.Multiplication.VariableGidney.prefix_size_le width modulus width (le_refl width)
  have embedded : (NativeProductFrame.body width modulus).size =
      1 + (MAU.Multiplication.VariableGidney.program width modulus).size :=
    UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size (ProductPlacement.historyWidth width) _
  rw [embedded]
  change (MAU.Multiplication.VariableGidney.program width modulus).size ≤ _ at word
  omega

/-- The exact variable product and both native placements use the width-only allowance. -/
lemma NativeProductFrame.program_size_le (width : Nat) (modulus : Fin (2 ^ width + 1)) :
    (NativeProductFrame.program width modulus).size ≤
      3 + width * (2 * MAU.Multiplication.VariableGidney.stageEventBound width + 2) := by
  have placed : (NativeProductFrame.program width modulus).size =
      1 + (NativeProductFrame.body width modulus).size := by
    unfold NativeProductFrame.program EncodedBit.FullPlacement.place
    exact UnitaryCircuit.unitaryCircuit_placeAt_size _ _ _ _ _
  rw [placed]
  have body := rawProduct_size_le width modulus
  omega

/-- The placed EEA forward is the actual flattened gate sequence. -/
lemma NativeEEAFrame.forward_size_le (modulus : Nat) (prime : Nat.Prime modulus) :
    (NativeEEAFrame.forward modulus prime).size ≤
      2 * ForwardResources.inPlaceBound modulus.size + 1 :=
  EncodedBit.GateSpec.gateSpec_programList_size_le (QubitLayout.canonical _) .empty
    (NativeEEAFrame.forwardGates modulus prime) _
    (InPlaceControlled.forward_length_bound modulus prime)

/-- Literal reversal and workspace reuse retain the full independent in-place bound. -/
lemma NativeEEAFrame.backward_size_le (modulus : Nat) (prime : Nat.Prime modulus) :
    (NativeEEAFrame.backward modulus prime).size ≤
      2 * ForwardResources.inPlaceBound modulus.size + 1 :=
  EncodedBit.GateSpec.gateSpec_programList_size_le (QubitLayout.canonical _) .empty
    (NativeEEAFrame.backwardGates modulus prime) _
    (InPlaceControlled.backward_length_bound modulus prime)

/-- The multiplication's independently reused forward word has the same list-length allowance. -/
lemma NativeReusedEEA.forward_size_le (modulus : Nat) (prime : Nat.Prime modulus) :
    (NativeReusedEEA.forward modulus prime).size ≤
      2 * ForwardResources.inPlaceBound modulus.size + 1 := by
  have count : (NativeReusedEEA.forwardGates modulus prime).length ≤
      ForwardResources.inPlaceBound modulus.size := by
    simpa only [NativeReusedEEA.forwardGates, List.length_reverse] using
      InPlaceControlled.backward_length_bound modulus prime
  exact EncodedBit.GateSpec.gateSpec_programList_size_le (QubitLayout.canonical _) .empty
    (NativeReusedEEA.forwardGates modulus prime) _ count

end

end QuantumAlg.MeasuredUncompute
