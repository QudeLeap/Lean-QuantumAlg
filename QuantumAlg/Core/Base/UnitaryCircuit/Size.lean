/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.UnitaryCircuit.Construction
import all QuantumAlg.Core.Base.UnitaryCircuit.Construction
import all QuantumAlg.Core.Base.UnitaryCircuit.Sequence

/-!
# Static size of the complete stored unitary construction

Every syntax node and every stored subtree contributes. Exact repetition stores
its body once; an indexed product stores its start and every finite indexed item.
This counts syntax nodes, not runtime events or binary encoding length.
-/

namespace QuantumAlg.UnitarySequence

open scoped BigOperators

variable {gates : GateModel} {oracles : OracleModel}

/-- Count the actual complete fixed unitary syntax tree. -/
@[expose] public def size {count : Nat} {layout : QuantumLayout count}
    (sequence : UnitarySequence gates oracles layout) : Nat :=
  match sequence with
  | .id _ => 1
  | .leaf _ => 1
  | .seq left right => 1 + left.size + right.size
  | .embed _ body => 1 + body.size
  | .parallel left right _ _ _ => 1 + left.size + right.size
  | .iterate _ body => 1 + body.size
  | .indexedProduct _ _ start step => 1 + start.size + ∑ index, (step index).size
  | .macroCall _ body => 1 + body.size

end QuantumAlg.UnitarySequence

namespace QuantumAlg.UnitaryCircuit

/-- The circuit wrapper exposes the size of its sole actual construction tree. -/
@[expose] public def size {gates : GateModel} {oracles : OracleModel}
    {count : Nat} {layout : QuantumLayout count}
    (program : UnitaryCircuit gates oracles layout) : Nat :=
  program.sequence.size

end QuantumAlg.UnitaryCircuit
