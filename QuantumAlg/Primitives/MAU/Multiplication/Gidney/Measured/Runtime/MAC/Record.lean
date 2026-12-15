/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.MAC.Program
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Row.Execution

/-!
# Complete chronological runtime MAC records

Actual finite row outcomes compose through their returned Store and hidden
service state. The original History and arbitrary Reference remain in the
same complete recorded instrument; no selected mathematical action replaces
an actual execution branch.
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

/-- Every chronological outcome includes the real prefix Store and the next actual row record. -/
def prefixActual (layout : Measured.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    (count : Nat) → (bounded : count ≤ width) →
      RecordedInstrument.Packed
        (prefixProgram layout physical sameWires coefficient modulus count bounded) environment
  | 0, _ => (Capacity.identityInstrument environment).recorded.pack
  | count + 1, bounded => by
      let first := prefixActual layout physical sameWires coefficient modulus environment
        count (by omega)
      let last := Row.actual layout ⟨count, by omega⟩ physical sameWires
        coefficient modulus environment
      letI : Fintype first.1 := first.2.1
      letI : Fintype last.1 := last.2.1
      exact (first.2.2.seq last.2.2).pack

/-- The full instrument uses the same public-width program and its literal empty case. -/
def actual (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    {width : Nat} → (layout : Frame encoding width) →
      (coefficient : CInputRef ctx (.unsignedWord width)) →
      (modulus : CInputRef ctx (.unsignedWord (width + 1))) →
        RecordedInstrument.Packed
          (program physical sameWires layout coefficient modulus) environment
  | 0, _, _, _ => (Capacity.identityInstrument environment).recorded.pack
  | width + 1, layout, coefficient, modulus =>
      prefixActual layout physical sameWires coefficient modulus environment (width + 1) le_rfl

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.MAC
