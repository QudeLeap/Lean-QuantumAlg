/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Negative.Program
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.MAC.Record
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Row.Record

/-!
# Complete records of actual negative preparation and forward MAC execution

All five deterministic native results and the actual MAC outcomes remain in
one chronological record. Both real scopes use their matching pushes/pops,
with the original hidden state, arbitrary Reference and incoming History.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Negative

noncomputable section

open Execution Execution.Instrument ClassicalRoutines.Modular
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- Each real native classical instruction contributes its full record and identity operator. -/
def nativeActual {input output : CShape} (operation : ClassicalOp input output ctx ctx)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    RecordedInstrument (BitWord.instruction (execution :=
      .quantum AlgorithmGate.model oracles BitWord.model services) operation) Unit environment :=
  Row.deterministic (BitWord.instruction (execution :=
    .quantum AlgorithmGate.model oracles BitWord.model services) operation) environment
    (BitWord.instructionStep (execution :=
      .quantum AlgorithmGate.model oracles BitWord.model services) operation)
    (fun _ _ _ state => BitWord.bitWord_instruction_execute operation environment state)

/-- The five chronological native outcomes retain every actual intermediate Store. -/
def bodyActual (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (scratch : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    RecordedInstrument (body coefficient modulus scratch output)
      (Unit × (Unit × (Unit × (Unit × Unit)))) environment :=
  (nativeActual (load coefficient scratch) environment).seq
    ((nativeActual (reduce modulus scratch) environment).seq
      ((nativeActual (subtract modulus scratch) environment).seq
        ((nativeActual (reduce modulus scratch) environment).seq
          (nativeActual (finish scratch output) environment))))
/-- The real extended-scratch scope preserves the entire preparation record. -/
def prepareActual (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) : RecordedInstrument.Packed
        (prepare coefficient modulus output) environment :=
  packedWorkspace ctx.canonicalFreshKey (.unsignedWord (width + 1)) ctx.canonicalFreshKey_fresh
    ((bodyActual (Row.underWeight coefficient (width + 1)) (Row.underWeight modulus (width + 1))
      (Row.weightCell ctx (width + 1))
      (output.underWorkspace ctx.canonicalFreshKey (.unsignedWord (width + 1))
        ctx.canonicalFreshKey_fresh)
      environment).pack)
/-- The actual prepared Store feeds the same complete forward MAC instrument. -/
def positiveActual (layout : MAC.Frame encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) : RecordedInstrument.Packed
        (positiveProgram layout physical sameWires coefficient modulus) environment := by
  unfold positiveProgram
  apply packedWorkspace
  let first := prepareActual (Row.underWeight coefficient width) (Row.underWeight modulus width)
    (Row.weightCell ctx width) environment
  let last := MAC.actual (width := width) (ctx := Row.weightCtx ctx width)
    physical sameWires environment layout
    (NativePower.wordRead (Row.weightCell ctx width)) (Row.underWeight modulus width)
  letI : Fintype first.1 := first.2.1
  letI : Fintype last.1 := last.2.1
  exact (first.2.2.seq last.2.2).pack

/-- The complete negative MAC instrument follows exactly the public-width program dispatch. -/
def actual (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    {width : Nat} → (layout : MAC.Frame encoding width) →
      (coefficient : CInputRef ctx (.unsignedWord width)) →
      (modulus : CInputRef ctx (.unsignedWord (width + 1))) →
        RecordedInstrument.Packed
          (program physical sameWires layout coefficient modulus) environment
  | 0, _, _, _ => (Capacity.identityInstrument environment).recorded.pack
  | width + 1, layout, coefficient, modulus =>
      positiveActual (width := width + 1) layout physical sameWires coefficient modulus environment

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Negative
