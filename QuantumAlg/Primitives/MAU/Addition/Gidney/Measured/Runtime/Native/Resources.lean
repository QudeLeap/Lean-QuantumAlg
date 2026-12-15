/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Bits

/-!
# Exact resources of concatenated native words in the caller's model

The physical placement preserves the complete event list and its sequential
dependency evaluation. Classical operations and persistent services remain
the caller's original model parameters. Durations are arbitrary, so the
same identities apply to quantum time and individual native coordinates.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime

noncomputable section

open EncodedBit

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {oracles : OracleModel}
  {ctx : RuntimeCtx .quantum} (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (operations : ClassicalOpModel) (services : ClassicalOracleModel)

lemma native_nil_eventTrace :
    (native (oracles := oracles) physical sameWires []).eventTrace operations services = [] := rfl

lemma native_nil_depthEval
    (duration : Resource.Event (.quantum AlgorithmGate.model oracles operations services) → Nat) :
    DepthExpr.depthEval duration
      ((native physical sameWires []).eventDepth operations services) = 0 := rfl

/-- Concatenation preserves the full ordered native events, with no projected event model. -/
lemma native_append_eventTrace (left right : List (GateSpec encoding)) :
    (native (oracles := oracles) physical sameWires (left ++ right)).eventTrace
        operations services =
      (native physical sameWires left).eventTrace operations services ++
        (native physical sameWires right).eventTrace operations services := by
  induction left with
  | nil => rfl
  | cons gate rest induction =>
      change (gate.program physical oracles).eventTrace operations services ++
        (native physical sameWires (rest ++ right)).eventTrace operations services =
          ((gate.program physical oracles).eventTrace operations services ++
            (native physical sameWires rest).eventTrace operations services) ++
              (native physical sameWires right).eventTrace operations services
      exact (congrArg
        (List.append ((gate.program physical oracles).eventTrace operations services))
          induction).trans (List.append_assoc _ _ _).symm

/-- Any independent event durations add along the same actual sequential native word. -/
lemma native_append_depthEval
    (duration : Resource.Event (.quantum AlgorithmGate.model oracles operations services) → Nat)
    (left right : List (GateSpec encoding)) :
    DepthExpr.depthEval duration
        ((native physical sameWires (left ++ right)).eventDepth operations services) =
      DepthExpr.depthEval duration
          ((native physical sameWires left).eventDepth operations services) +
        DepthExpr.depthEval duration
          ((native physical sameWires right).eventDepth operations services) := by
  induction left with
  | nil => exact (Nat.zero_add _).symm
  | cons gate rest induction =>
      change DepthExpr.depthEval duration ((gate.program physical oracles).eventDepth
          operations services) +
        DepthExpr.depthEval duration
          ((native physical sameWires (rest ++ right)).eventDepth operations services) =
        (DepthExpr.depthEval duration ((gate.program physical oracles).eventDepth
            operations services) +
          DepthExpr.depthEval duration
            ((native physical sameWires rest).eventDepth operations services)) +
          DepthExpr.depthEval duration
            ((native physical sameWires right).eventDepth operations services)
      exact (congrArg
        (fun tail => DepthExpr.depthEval duration
          ((gate.program physical oracles).eventDepth operations services) + tail)
        induction).trans (Nat.add_assoc _ _ _).symm

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime
