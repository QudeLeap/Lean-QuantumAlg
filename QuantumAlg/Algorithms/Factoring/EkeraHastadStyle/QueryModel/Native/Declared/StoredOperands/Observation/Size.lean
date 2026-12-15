/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Observation
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse.Reset.Resources
import all QuantumAlg.Components.Gates.Hadamard.Layer.Size
import all QuantumAlg.Primitives.QFT.Native.Size
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Execution.Measurement.Size

/-!
# Independent stored size of one fixed paid observation

The fixed Hadamard, typed query, inverse Fourier pair, two packs, and
reset branches are accounted for by native tree bounds. The formulas depend
only on the declared widths.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

/-- Independent size allowance for the paid and measured body before the outer sample copy. -/
def observationSizeLimit (N : Nat) : Nat :=
  18 * (arithmeticBits N + 1) + 40 + 4 * measurementBits N +
    QuantumFourierTransform.Native.inverseCodeSize (tradeoffBits N + shortLogBits N) +
    QuantumFourierTransform.Native.inverseCodeSize (tradeoffBits N)

/-- Both reset arms and one actual lexical bit per original system contribute. -/
def resetSizeLimit (N : Nat) : Nat :=
  9 * ShortDLP.totalQubits (Native.parameters N) + 5

private lemma prepareWord_size (N : Nat) : (canonicalPrep N).size = 2 * measurementBits N + 2 := by
  unfold canonicalPrep ShortDLP.DeclaredStage.prepare
  rw [UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size]
  have prep := Gate.HadamardLayer.circuit_size
    (ShortDLP.DeclaredStage.oracle N (Native.parameters N))
    (ShortDLP.firstBits (Native.parameters N) + (Native.parameters N).ell)
  have width : ShortDLP.firstBits (Native.parameters N) + (Native.parameters N).ell =
      measurementBits N := rfl
  calc
    _ = 1 + (2 * (ShortDLP.firstBits (Native.parameters N) + (Native.parameters N).ell) + 1) :=
      congrArg (1 + ·) prep
    _ = _ := by rw [width]; omega

private lemma readoutWord_size_le (N : Nat) :
    (canonicalReadout N).size ≤ 2 +
      QuantumFourierTransform.Native.inverseCodeSize (tradeoffBits N + shortLogBits N) +
      QuantumFourierTransform.Native.inverseCodeSize (tradeoffBits N) := by
  let executionOracle := ShortDLP.DeclaredStage.oracle N (Native.parameters N)
  let leftWidth := tradeoffBits N + shortLogBits N
  let rightWidth := tradeoffBits N
  have leftCode := QuantumFourierTransform.Native.inverseCircuit_size_le executionOracle leftWidth
  have rightCode := QuantumFourierTransform.Native.inverseCircuit_size_le executionOracle rightWidth
  unfold canonicalReadout ShortDLP.DeclaredStage.readout ShortDLP.DeclaredStage.readoutPair
  rw [UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size,
    UnitaryCircuit.unitaryCircuit_parallel_size, UnitaryCircuit.unitaryCircuit_relabel_size]
  change 1 + (1 + (QuantumFourierTransform.Native.inverseCircuit executionOracle leftWidth).size +
    (QuantumFourierTransform.Native.inverseCircuit executionOracle rightWidth).size) ≤
      2 + QuantumFourierTransform.Native.inverseCodeSize leftWidth +
        QuantumFourierTransform.Native.inverseCodeSize rightWidth
  omega

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef base (ParameterShape N))

/-- Every stored constructor of the actual measured body is counted. -/
lemma sampleBody_size_le : (sampleBody base noQuantum N modulus parameter).size ≤
    observationSizeLimit N := by
  unfold sampleBody sampleStage
  rw [Circuit.circuit_seq_size, Circuit.circuit_seq_size, Circuit.measurementSequence_size,
    Circuit.circuit_classical_size, scopedStage_size, prepareWord_size, readouts, List.length_ofFn]
  have fourier := readoutWord_size_le N
  unfold observationSizeLimit
  omega

/-- The actual parallel reset has the old physical bank width and bounded stored syntax. -/
lemma resetBank_size_le : (resetBank base noQuantum N).size ≤ resetSizeLimit N := by
  unfold resetBank
  rw [ZReset.BankParallel.code_size, context_width base noQuantum N]
  unfold resetSizeLimit
  split <;> omega

/-- Complete later code includes the actual reset, selected body and their composition. -/
lemma reusedCode_size_le : (reusedCode base noQuantum N modulus parameter).size ≤
    resetSizeLimit N + observationSizeLimit N + 1 := by
  have reset := resetBank_size_le base noQuantum N
  have observed := sampleBody_size_le base noQuantum N modulus parameter
  rw [reusedCode, Circuit.circuit_seq_size]
  omega

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
