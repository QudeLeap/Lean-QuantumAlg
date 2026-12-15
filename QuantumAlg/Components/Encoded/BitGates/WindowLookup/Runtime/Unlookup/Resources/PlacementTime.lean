/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit
import all QuantumAlg.Components.Classical.Model.BitWord
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting.QuantumTime

/-! # Quantum duration of the placed native unary word -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeUnlookup

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)

private lemma placed_quantumTime
    (program : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum) (path : Unit) :
    (SelectorFrame.placedCircuit (services := services) (operations := BitWord.model)
      physical sameWires program).depth Resource.Event.quantumDuration path =
      program.evaluatedEventDepth Resource.Event.quantumDuration := by
  change DepthExpr.depthEval Resource.Event.quantumDuration
    ((unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires program).eventDepth
      BitWord.model services) = _
  rw [unitaryOfEqualWires_depth, UnitaryCircuit.unitaryCircuit_quantumDuration_classical_context]

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeUnlookup
