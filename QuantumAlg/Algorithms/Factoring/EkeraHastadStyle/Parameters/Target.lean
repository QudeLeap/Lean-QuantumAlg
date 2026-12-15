/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Execution
import all QuantumAlg.Components.Classical.Modular.NativePower.Target.Construction
import all QuantumAlg.Components.GateModel.Algorithm

/-! # Paid native target preparation for the compiled and declared short-log models -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.StoredTarget

noncomputable section

open Execution ClassicalRoutines

abbrev targetModel (oracle : OracleModel) : ExecutionModel :=
  .quantum AlgorithmGate.model oracle BitWord.model .empty

variable {ctx : RuntimeCtx .quantum} {N : Nat}

/-- The real caller-owned cells read and written by one trial's input setup. -/
structure Cells (ctx : RuntimeCtx .quantum) (N : Nat) where
  generator : CWriteRef ctx (.unsignedWord (arithmeticBits N))
  exponent : CWriteRef ctx (.unsignedWord (arithmeticBits N + 1))
  encodedGenerator : CWriteRef ctx (.canonicalResidue (arithmeticBits N))
  target : CWriteRef ctx (.unsignedWord (arithmeticBits N))

private abbrev readCell {shape : CShape} (cell : CWriteRef ctx shape) :
    CInputRef ctx shape := .storage cell.toCStorageRef

/-- The complete actual classical setup, with the original target computed from real operands. -/
def setupForOracle (oracle : OracleModel)
    (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef ctx (ParameterShape N)) (cells : Cells ctx N) :
    Circuit (targetModel oracle) ctx ctx :=
  Modular.NativePower.Target.code (model := targetModel oracle)
      (modulusBits N) (arithmeticBits N)
    modulus (.first parameter) cells.generator cells.encodedGenerator cells.exponent cells.target

/-- The exact paid setup record, including the runtime exponent-bit decisions. -/
def setupStepForOracle (oracle : OracleModel)
    (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef ctx (ParameterShape N)) (cells : Cells ctx N)
    (before : Store ctx) : Store ctx × (setupForOracle oracle modulus parameter cells).Path :=
  let generator := BitWord.instructionStep (execution := targetModel oracle)
    (Modular.NativePower.Target.resizedBase (model := targetModel oracle)
      (modulusBits N) (arithmeticBits N)
      (.first parameter) cells.generator) before
  let encoded := BitWord.instructionStep (execution := targetModel oracle)
    (Modular.NativePower.Target.canonicalBase (model := targetModel oracle) (arithmeticBits N)
      (readCell cells.generator) cells.encodedGenerator) generator.1
  let decremented := BitWord.instructionStep (execution := targetModel oracle)
    (Modular.NativePower.Target.subtractOne (model := targetModel oracle) (arithmeticBits N) modulus
      cells.exponent) encoded.1
  let exponent := BitWord.instructionStep (execution := targetModel oracle)
    (Modular.NativePower.Target.halveExponent (model := targetModel oracle)
      (arithmeticBits N) cells.exponent)
    decremented.1
  let target := Modular.NativePower.Runtime.intoStep (model := targetModel oracle) modulus
    (readCell cells.encodedGenerator) (readCell cells.exponent) cells.target exponent.1
  (target.1, (generator.2, (encoded.2, (decremented.2, (exponent.2, target.2)))))

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.StoredTarget
