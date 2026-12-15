/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Circuit
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Base.UnitaryCircuit.Realization.Placement
import all QuantumAlg.Core.Execution.Quantum.Query.Word
import all QuantumAlg.Core.Execution.Quantum.Query.Word.Instruction
import all QuantumAlg.Core.Execution.Quantum.Query.Word.Placement
import all QuantumAlg.Components.Classical.Model.BitWord

/-!
# One public-capacity Shor query on its actual stored base

The declared model and bank are fixed by the public capacity. The original
modular XOR interpretation supplies the modulus, while the actual stored base
selects its admitted token. The Hadamard and inverse Fourier layers remain the
source's original ordered native words.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery

open Execution

noncomputable section

/-- A fixed width declaration of the existing ordinary XOR query. -/
abbrev model (width : Nat) : ExecutionModel :=
  .quantum AlgorithmGate.model (DeclaredSource.model width (2 * width)) BitWord.model .empty

/-- Every legal modulus uses the original declared oracle at the fixed capacity. -/
def environment {N width : Nat} (bounds : RegisterBounds N width) : (model width).Environment :=
  ⟨DeclaredSource.interpretation bounds (2 * width), ()⟩

/-- The phase wires and the complete XOR target at the supplied public width. -/
abbrev layout (width : Nat) : QuantumLayout (2 * width + width) :=
  (QuantumSignature.qubits (2 * width + width)).canonicalPlacement.layout

variable {ctx : RuntimeCtx .quantum} {width : Nat}
    (wires : (layout width).wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord width))

private def bankEmbedding : QuantumLayout.Embedding (layout width) ctx.quantumLayout where
  position := (positionsOfEqualWires (layout width) ctx.quantumLayout wires).toEmbedding
  wire_eq := wireAtCorrespondingPosition (layout width) ctx.quantumLayout wires

/-- The original query indexed by the real stored base and placed on the same actual bank. -/
def descriptor : (DeclaredSource.model width (2 * width)).WordQuery
    ctx width (2 * width + width) where
  source := .directWord rfl base
  signature := fun _ => rfl
  position := (positionsOfEqualWires (layout width) ctx.quantumLayout wires).toEmbedding
  dimensions index := by
    change (ctx.quantumLayout.wire (positionsOfEqualWires
      (layout width) ctx.quantumLayout wires index)).dimension = 2
    rw [wireAtCorrespondingPosition]
    rfl

/-- The source's native Hadamard word at the actual bank positions. -/
def prepare : Circuit (model width) ctx ctx :=
  .unitary (unitaryOfEqualWires (layout width) ctx.quantumLayout wires
    (DeclaredSource.initialLayer width (2 * width)))

/-- The actual stored base selects exactly one ordinary oracle call. -/
def invoke : Circuit (model width) ctx ctx := .wordQuery (descriptor wires base)

/-- The source's native inverse Fourier word at the same actual bank positions. -/
def transform : Circuit (model width) ctx ctx :=
  .unitary (unitaryOfEqualWires (layout width) ctx.quantumLayout wires
    (DeclaredSource.readoutLayer width (2 * width)))

/-- A fixed three-stage runtime word independent of the mathematical modulus and base. -/
def code : Circuit (model width) ctx ctx :=
  .seq (.seq (prepare wires) (invoke wires base)) (transform wires)

/-- On any supported Store and external Reference block the query uses the real stored token. -/
lemma invoke_execute (runEnvironment : (model width).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference ((model width).HiddenState × History)) :
    (invoke wires base).execute runEnvironment Reference state =
      (descriptor wires base).execute runEnvironment state := rfl

/-- The recorded path word equals the actual stored base encoding. -/
lemma invoke_read_base (store : Store ctx) :
    .unsignedWord ((descriptor wires base).readWord store) = store.read base :=
  (descriptor wires base).wordQuery_readWord_value rfl store

private lemma application_eq (word : Fin (2 ^ width)) :
    (descriptor wires base).application word =
      (⟨⟨word, (QuantumSignature.qubits (2 * width + width)).canonicalPlacement⟩,
        bankEmbedding wires⟩ : OracleModel.Application
          (DeclaredSource.model width (2 * width)) ctx.quantumLayout) := by
  change OracleModel.Application.ofPositions (DeclaredSource.model width (2 * width))
    word ctx.quantumLayout (bankEmbedding wires).position _ = _
  exact OracleModel.Application.ofPositions_eq_embedding _ _ _ _

/-- The selected physical query equals the original granted oracle on the complete bank. -/
lemma invoke_operator (runEnvironment : (model width).Environment) (store : Store ctx) :
    (descriptor wires base).localOperator runEnvironment store =
      (unitaryOfEqualWires (layout width) ctx.quantumLayout wires
        (DeclaredSource.oracleLayer width (2 * width) AlgorithmGate.model
          ((descriptor wires base).readWord store))).matrix runEnvironment.quantum := by
  let word := (descriptor wires base).readWord store
  change ((descriptor wires base).application word).operator runEnvironment.quantum =
    ((DeclaredSource.oracleLayer width (2 * width) AlgorithmGate.model word).embed
      (bankEmbedding wires)).matrix runEnvironment.quantum
  rw [application_eq, UnitaryCircuit.embed_matrix, DeclaredSource.oracleLayer,
    UnitaryCircuit.query_matrix, OracleModel.Application.queryApplication_onPlacement_operator]
  rfl

/-- Each stored-base path keeps the complete actual quantum and external-reference block. -/
lemma invoke_block (runEnvironment : (model width).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference ((model width).HiddenState × History))
    (record : Store ctx × ((model width).HiddenState × History)) :
    ((invoke wires base).execute runEnvironment Reference state).block
      ((descriptor wires base).record record) =
      DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor ((unitaryOfEqualWires (layout width) ctx.quantumLayout wires
          (DeclaredSource.oracleLayer width (2 * width) AlgorithmGate.model
            ((descriptor wires base).readWord record.1))).matrix runEnvironment.quantum)
          (1 : UnitaryOperator Reference)) (state.block record) := by
  rw [invoke_execute, OracleModel.WordQuery.wordQuery_execute_chosen_block, invoke_operator]

/-- Every actual query path emits exactly the original declared oracle coordinate. -/
lemma invoke_eventTrace (path : (invoke wires base).Path) :
    (invoke wires base).eventTrace path = [.oracle .modularExponentiation] := rfl

/-- One query node accounts for every possible stored base. -/
lemma invoke_size : (invoke wires base).size = 1 := rfl

/-- The whole actual stored-token circuit follows the original chronological resource trace. -/
lemma code_eventTrace (path : (code wires base).Path) :
    (code wires base).eventTrace path =
      (DeclaredSource.circuit width (2 * width) path.1.2).eventTrace BitWord.model .empty := by
  change ((unitaryOfEqualWires (layout width) ctx.quantumLayout wires
    (DeclaredSource.initialLayer width (2 * width))).eventTrace BitWord.model .empty ++
    (invoke wires base).eventTrace path.1.2) ++
      (unitaryOfEqualWires (layout width) ctx.quantumLayout wires
        (DeclaredSource.readoutLayer width (2 * width))).eventTrace BitWord.model .empty = _
  rw [unitaryOfEqualWires_trace, unitaryOfEqualWires_trace, invoke_eventTrace]
  rfl

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery
