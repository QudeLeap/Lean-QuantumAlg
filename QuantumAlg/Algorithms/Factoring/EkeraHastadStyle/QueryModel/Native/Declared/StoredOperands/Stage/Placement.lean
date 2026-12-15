/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Placement
import all QuantumAlg.Primitives.ShortDLP.Oracle.Stage
import all QuantumAlg.Core.Execution.Context.Layout.Unitary

/-!
# Exact placed operator of the chronological short-DLP stage

The old original-width operator factors into the actually placed preparation,
one original declared query, and the original inverse Fourier word.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {N : Nat}
    (wires : (layout N).wires = ctx.quantumLayout.wires)

/-- The original parallel Hadamards on the actual bank. -/
def preparationWord :
    UnitaryCircuit AlgorithmGate.model (ShortDLP.declaredModel N (Native.parameters N))
      ctx.quantumLayout :=
  unitaryOfEqualWires (layout N) ctx.quantumLayout wires
    (ShortDLP.DeclaredStage.prepare N (Native.parameters N))

/-- The original parallel inverse Fourier words on the actual bank. -/
def readoutWord :
    UnitaryCircuit AlgorithmGate.model (ShortDLP.declaredModel N (Native.parameters N))
      ctx.quantumLayout :=
  unitaryOfEqualWires (layout N) ctx.quantumLayout wires
    (ShortDLP.DeclaredStage.readout N (Native.parameters N))

include wires in
/-- The same canonical wires determine the old native placement. -/
lemma stageWires : ctx.quantumWires = (Native.layout N).wires :=
  ctx.quantumLayout_wires.symm.trans wires.symm

/-- The chronological physical factors multiply to the exact old source operator. -/
lemma placed_stage_operator (environment : (model N).Environment)
    (parameter : (ParameterShape N).Value) :
    (readoutWord wires).matrix environment.quantum *
      ((unitaryOfEqualWires (layout N) ctx.quantumLayout wires
        (ShortDLP.declaredCircuit AlgorithmGate.model N (Native.parameters N)
          (parameterUnit parameter) (parameterTarget parameter))).matrix environment.quantum *
        (preparationWord wires).matrix environment.quantum) =
      (Native.declaredMember N (stageWires wires) parameter).matrix environment.quantum := by
  simp only [readoutWord, preparationWord, Native.declaredMember, ShortDLP.DeclaredStage.circuit,
    unitaryOfEqualWires_matrix, UnitaryCircuit.seq_matrix,
    UnitaryOperator.unitaryOperator_reindex_mul, mul_assoc]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
