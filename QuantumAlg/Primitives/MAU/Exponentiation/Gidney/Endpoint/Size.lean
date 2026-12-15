/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Endpoint.Execution
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Endpoint.Execution
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Native.Program
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Native.Placement
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Program
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Oracle
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Copy
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Resources
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Stage
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size

/-! # Static size of arithmetic native exponentiation and its actual adjoint -/

namespace QuantumAlg.MAU.Exponentiation.Gidney

open EncodedBit.GateSpec UnitaryCircuit

noncomputable section

private lemma bits_size_le (exponentWidth width : Nat) (modulus : Fin (2 ^ width + 1))
    (base : (ZMod modulus.val)ˣ) (bits : List (Fin exponentWidth)) :
    (programForBits exponentWidth width modulus base bits).size ≤
      1 + bits.length * (2 * stageEventBound width + 2) := by
  induction bits with
  | nil =>
      change 1 ≤ 1 + 0 * (2 * stageEventBound width + 2)
      omega
  | cons bit rest ih =>
      have stage : (stageProgram exponentWidth width modulus base bit).size ≤
          2 * stageEventBound width + 1 :=
        gateSpec_programList_size_le _ .empty (stageGates exponentWidth width modulus base bit)
          (stageEventBound width)
          (gidneyExponentStageGates_length_bound exponentWidth width modulus base bit)
      rw [programForBits, unitaryCircuit_seq_size, List.length_cons, Nat.succ_mul]
      omega

private lemma forward_size_le (exponentWidth width : Nat) (modulus : Fin (2 ^ width + 1))
    (base : (ZMod modulus.val)ˣ) :
    (forwardProgram exponentWidth width modulus base).size ≤
      2 + exponentWidth * (2 * stageEventBound width + 2) := by
  have sized := bits_size_le exponentWidth width modulus base (List.ofFn fun bit => bit)
  rw [List.length_ofFn] at sized
  change (program exponentWidth width modulus base).size ≤
    1 + exponentWidth * (2 * stageEventBound width + 2) at sized
  have embedded : (forwardProgram exponentWidth width modulus base).size =
      1 + (program exponentWidth width modulus base).size :=
    unitaryCircuit_onBinaryPrefix_size width (program exponentWidth width modulus base)
  omega

private lemma placed_size_le (exponentWidth width : Nat) (modulus : Fin (2 ^ width + 1))
    (base : (ZMod modulus.val)ˣ) :
    (placedArithmeticOracle exponentWidth width modulus base).size ≤
      9 + 3 * (exponentWidth * (2 * stageEventBound width + 2)) + 2 * width := by
  let program := forwardProgram exponentWidth width modulus base
  have forward : program.size ≤ 2 + exponentWidth * (2 * stageEventBound width + 2) :=
    forward_size_le exponentWidth width modulus base
  have undo : (program.dagger (AlgorithmGate.oracleFreeAdjoints .empty)).size + 1 ≤
      2 * program.size :=
    AlgorithmGate.oracleFreeAdjoints_size_le .empty program
  have copy : (copyProgram exponentWidth width).size = 2 * width + 1 := by
    unfold copyProgram
    rw [gateSpec_programList_size, gidneyExponentCopy_gate_count]
  have placed : (placedArithmeticOracle exponentWidth width modulus base).size =
      1 + (oracleProgram exponentWidth width modulus base).size := by
    unfold placedArithmeticOracle
    exact unitaryCircuit_placeAt_size _ _ _ _ _
  have body : (oracleProgram exponentWidth width modulus base).size =
      1 + program.size + (1 + (copyProgram exponentWidth width).size +
        (program.dagger (AlgorithmGate.oracleFreeAdjoints .empty)).size) := rfl
  rw [placed, body, copy]
  omega

private lemma source_size_le (exponentWidth width : Nat) (modulus : Fin (2 ^ width + 1))
    (positive : 0 < modulus.val) (base : (ZMod modulus.val)ˣ) :
    (arithmeticNativeSourceProgram exponentWidth width modulus positive base).size ≤
      13 + 3 * (exponentWidth * (2 * stageEventBound width + 2)) + 6 * width := by
  have load := identityLoadProgram_eventCount exponentWidth width modulus positive
  have unload := identityUnloadProgram_eventCount exponentWidth width modulus positive
  have loadSize : (identityLoadProgram exponentWidth width modulus positive).size =
      2 * (identityLoadProgram exponentWidth width modulus positive).eventCost.card + 1 :=
    gateSpec_programList_size_eventCard _ .empty _
  have unloadSize : (identityUnloadProgram exponentWidth width modulus positive).size =
      2 * (identityUnloadProgram exponentWidth width modulus positive).eventCost.card + 1 :=
    gateSpec_programList_size_eventCard _ .empty _
  have actual := placed_size_le exponentWidth width modulus base
  rw [arithmeticNativeSourceProgram, unitaryCircuit_seq_size, unitaryCircuit_seq_size]
  omega

/-- The fixed widths bound both traversals, the copy, both loaders and the actual placements. -/
public def codeSizeLimit (exponentWidth width : Nat) : Nat :=
  17 + 3 * (exponentWidth * (2 * stageEventBound width + 2)) + 6 * width

/-- The actual complete arithmetic run satisfies the static allowance. -/
public lemma algorithm_codeSize_le (exponentWidth width : Nat)
    (modulus : Fin (2 ^ width + 1)) (positive : 0 < modulus.val)
    (base : (ZMod modulus.val)ˣ) :
    (algorithm exponentWidth width modulus positive base).run.code.size ≤
      codeSizeLimit exponentWidth width := by
  have source := source_size_le exponentWidth width modulus positive base
  have embedded : (arithmeticNativeUnitary exponentWidth width modulus positive base).size =
      1 + (arithmeticNativeSourceProgram exponentWidth width modulus positive base).size := by
    unfold arithmeticNativeUnitary
    exact Execution.unitaryOfEqualWires_size _ _ _ _
  change 1 + 1 + (1 + (arithmeticNativeUnitary exponentWidth width modulus positive base).size) ≤
    17 + 3 * (exponentWidth * (2 * stageEventBound width + 2)) + 6 * width
  omega

end

end QuantumAlg.MAU.Exponentiation.Gidney
