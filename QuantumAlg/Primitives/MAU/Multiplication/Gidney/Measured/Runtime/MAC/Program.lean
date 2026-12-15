/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Row.Program

/-!
# Fixed-capacity runtime measured multiply-accumulate

The public width selects a fixed source-order row list. Each row loads and
multiplies its real stored coefficient before the actual measured reduction.
Zero width is a genuine identity with no unused measured bank requirement.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.MAC

noncomputable section

open Execution Execution.Instrument
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- Positive capacities use the original measured frame; zero capacity requires no physical bank. -/
def Frame (encoding : BinaryLabelEncoding Data) : Nat → Type
  | 0 => Unit
  | width + 1 => Measured.Layout encoding (width + 1)

/-- The public source order fixes every actual paid row, independently of stored data. -/
def prefixProgram (layout : Measured.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    (count : Nat) → count ≤ width →
      Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx
  | 0, _ => .id (model := .quantum AlgorithmGate.model oracles BitWord.model services) ctx
  | count + 1, bounded =>
      (prefixProgram layout physical sameWires coefficient modulus count (by omega)).seq
        (Row.program layout ⟨count, by omega⟩ physical sameWires coefficient modulus)

/-- The complete runtime multiply-accumulate scans the original public capacity exactly once. -/
def program (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) :
    {width : Nat} → Frame encoding width → CInputRef ctx (.unsignedWord width) →
      CInputRef ctx (.unsignedWord (width + 1)) →
        Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx
  | 0, _, _, _ => .id (model := .quantum AlgorithmGate.model oracles BitWord.model services) ctx
  | width + 1, layout, coefficient, modulus =>
      prefixProgram layout physical sameWires coefficient modulus (width + 1) le_rfl

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.MAC
