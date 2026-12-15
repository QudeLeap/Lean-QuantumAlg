/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Negative.Program
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Swap.Program

/-!
# Runtime controlled clean multiplication on the original physical words

The fixed public-capacity syntax performs an actual measured forward MAC,
the native Fredkin word exchange, and the measured negative MAC using three
real operand references. The inverse coefficient is an input read, never a
free literal or an uncharged inverse computation.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Clean

noncomputable section

open Execution Execution.Instrument EncodedBit ClassicalRoutines.Modular
open QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime
open QuantumAlg.MAU.Addition.Gidney.Measured
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {width : Nat}

/-- The actual native Fredkin word list is placed on the original complete physical frame. -/
def swap (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx :=
  .unitary (native physical sameWires layout.swapWordGates)

/-- Positive capacity executes the real forward MAC, native word exchange and negative inverse
MAC. -/
def positiveProgram (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx :=
  (MAC.program (width := width + 1) physical sameWires layout coefficient modulus).seq
    ((swap layout physical sameWires).seq
      (Negative.program (width := width + 1) physical sameWires layout inverse modulus))

/-- Only public capacity chooses syntax; all three mathematical operands remain actual reads. -/
def program (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) :
    {width : Nat} → MAC.Frame encoding width → CInputRef ctx (.unsignedWord width) →
      CInputRef ctx (.unsignedWord width) → CInputRef ctx (.unsignedWord (width + 1)) →
        Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx
  | 0, _, _, _, _ => .id (model := .quantum AlgorithmGate.model oracles BitWord.model services) ctx
  | _width + 1, layout, coefficient, inverse, modulus =>
      positiveProgram layout physical sameWires coefficient inverse modulus

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Clean
