/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Circuit
public import QuantumAlg.Core.Base.UnitaryCircuit.Size
import all QuantumAlg.Core.Execution.Circuit
import all QuantumAlg.Core.Base.UnitaryCircuit.Size

/-!
# Static size of complete execution syntax

The complete tree contributes independently of the input and selected path.
Both fixed conditional arms count, including an untaken arm.
Internal unitary syntax contributes in addition
to the enclosing execution node. Repetition counts its stored body once,
including zero repetitions; every physical embedding contributes its own node.
-/

namespace QuantumAlg.Circuit

noncomputable section

/-- Count every stored constructor and subtree in the fixed execution. -/
@[expose] public def size {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} {allowAllocation : Bool}
    (code : Circuit model pre post allowAllocation) : Nat :=
  match code with
  | .id _ => 1
  | .classical _ => 1
  | .classicalQuery _ => 1
  | .unitary program => 1 + program.size
  | .operandGate _ => 1
  | .wordQuery _ => 1
  | .measureZ _ _ => 1
  | .retain _ _ _ _ => 1
  | .prepareZero _ _ _ _ _ => 1
  | .seq first second => 1 + first.size + second.size
  | .ifBit _ whenTrue whenFalse => 1 + whenTrue.size + whenFalse.size
  | .ifOutcome _ _ whenEqual whenOther => 1 + whenEqual.size + whenOther.size
  | .iterate _ body => 1 + body.size
  | .workspace _ _ _ _ body => 1 + body.size
  | .embed _ body => 1 + body.size
  | .quantumLayoutView _ body => 1 + body.size
  | .parallelClassical _ _ first second => 1 + first.size + second.size
  | .parallelQuantum _ _ first second => 1 + first.size + second.size

end

end QuantumAlg.Circuit
