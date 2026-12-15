/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Physical
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Base.UnitaryCircuit.Realization.Placement
import all QuantumAlg.Core.Execution.Quantum.Query.Word
import all QuantumAlg.Core.Execution.Quantum.Query.Word.Instruction
import all QuantumAlg.Core.Execution.Quantum.Query.Word.Placement
import all QuantumAlg.Primitives.ShortDLP.Oracle.Declared

/-!
# The original declared short-DLP query with two paid operands

The original bank and query grant remain fixed. The generator and target come
from two actual words. The caller pays for their preparation before this node.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

private abbrev arity (N : Nat) := ShortDLP.totalQubits (Native.parameters N)

private abbrev layout (N : Nat) :=
  (QuantumSignature.qubits (arity N)).canonicalPlacement.layout

variable {ctx : RuntimeCtx .quantum} {N width : Nat}
  (wires : (layout N).wires = ctx.quantumLayout.wires)
  (generator target : CInputRef ctx (.unsignedWord width))

private def bankEmbedding : QuantumLayout.Embedding (layout N) ctx.quantumLayout where
  position := (positionsOfEqualWires (layout N) ctx.quantumLayout wires).toEmbedding
  wire_eq := wireAtCorrespondingPosition (layout N) ctx.quantumLayout wires

/-- Read the two existing paid words at the original full bank placement. -/
def descriptor :
    (ShortDLP.declaredModel N (Native.parameters N)).WordQuery ctx (width + width) (arity N) where
  source := .residuePair (modulus := N) rfl .groupOperation (fun _ => rfl) generator target
  signature := fun _ => rfl
  position := (bankEmbedding wires).position
  dimensions index := by
    change (ctx.quantumLayout.wire (positionsOfEqualWires
      (layout N) ctx.quantumLayout wires index)).dimension = 2
    rw [wireAtCorrespondingPosition]
    rfl

/-- The actual generator and paid target select one operation of the original grant. -/
def invoke : Circuit (model N) ctx ctx := .wordQuery (descriptor wires generator target)

/-- On supported stores the actual descriptor selects the exact original pair of unit labels. -/
lemma invoke_label [NeZero N] (store : Store ctx) (g x : (ZMod N)ˣ)
    (generatorEq : (store.read generator).toNat = (g : ZMod N).val)
    (targetEq : (store.read target).toNat = (x : ZMod N).val) :
    let query := descriptor wires generator target
    query.label (query.readWord store) = (g, x) := by
  exact (descriptor wires generator target).wordQuery_read_residue_pair_label
    (queryType := rfl) rfl store g x generatorEq targetEq

private lemma application_eq (word : Fin (2 ^ (width + width))) :
    let query := descriptor wires generator target
    query.application word =
      (⟨⟨query.label word, (QuantumSignature.qubits (arity N)).canonicalPlacement⟩,
        bankEmbedding wires⟩ : OracleModel.Application
          (ShortDLP.declaredModel N (Native.parameters N)) ctx.quantumLayout) := by
  change OracleModel.Application.ofPositions (ShortDLP.declaredModel N (Native.parameters N))
    ((descriptor wires generator target).label word) ctx.quantumLayout
    (bankEmbedding wires).position _ = _
  exact OracleModel.Application.ofPositions_eq_embedding _ _ _ _

/-- The operator is the original declared query at exactly the original physical placement. -/
lemma invoke_operator [NeZero N] (environment : (model N).Environment)
    (store : Store ctx) (g x : (ZMod N)ˣ)
    (generatorEq : (store.read generator).toNat = (g : ZMod N).val)
    (targetEq : (store.read target).toNat = (x : ZMod N).val) :
    (descriptor wires generator target).localOperator environment store =
      (unitaryOfEqualWires (layout N) ctx.quantumLayout wires
        (ShortDLP.declaredCircuit AlgorithmGate.model N (Native.parameters N) g x)).matrix
          environment.quantum := by
  unfold OracleModel.WordQuery.localOperator
  rw [application_eq, invoke_label wires generator target store g x generatorEq targetEq]
  change _ = ((ShortDLP.declaredCircuit AlgorithmGate.model N (Native.parameters N) g x).embed
    (bankEmbedding wires)).matrix environment.quantum
  rw [UnitaryCircuit.embed_matrix, ShortDLP.declaredCircuit, UnitaryCircuit.query_matrix,
    OracleModel.Application.queryApplication_onPlacement_operator]
  rfl

/-- The fixed query acts on the original complete record and preserves its external reference. -/
lemma invoke_block [NeZero N] (environment : (model N).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference ((model N).HiddenState × History))
    (entry : Store ctx × ((model N).HiddenState × History))
    (g x : (ZMod N)ˣ)
    (generatorEq : (entry.1.read generator).toNat = (g : ZMod N).val)
    (targetEq : (entry.1.read target).toNat = (x : ZMod N).val) :
    ((invoke wires generator target).execute environment Reference state).block
      ((descriptor wires generator target).record entry) =
      DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor ((unitaryOfEqualWires (layout N) ctx.quantumLayout wires
          (ShortDLP.declaredCircuit AlgorithmGate.model N (Native.parameters N) g x)).matrix
          environment.quantum) (1 : UnitaryOperator Reference)) (state.block entry) := by
  change ((descriptor wires generator target).execute environment state).block
    ((descriptor wires generator target).record entry) = _
  rw [OracleModel.WordQuery.wordQuery_execute_chosen_block,
    invoke_operator wires generator target environment entry.1 g x generatorEq targetEq]

/-- The existing grant charges one original coordinate on every path. -/
lemma invoke_eventTrace (path : (invoke wires generator target).Path) :
    (invoke wires generator target).eventTrace path = [.oracle .groupOperation] := rfl

/-- The same query keeps the original context and takes its one quantum step. -/
lemma invoke_quantumTime (path : (invoke wires generator target).Path) :
    (invoke wires generator target).quantumTime path = 1 := rfl

/-- All possible pairs share the one existing syntax node. -/
lemma invoke_size : (invoke wires generator target).size = 1 := rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
