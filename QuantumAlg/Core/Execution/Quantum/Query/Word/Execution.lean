/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Quantum.Query.Word
public import QuantumAlg.Core.Execution.State
public import QuantumAlg.Core.Base.UnitaryCircuit
import all QuantumAlg.Core.Execution.Quantum.Query.Word
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Base.UnitaryCircuit

/-!
# Complete records of a stored-word query

The same actual word selects one existing query occurrence and its event. The
operator comes only from the fixed execution environment. Classical storage,
persistent service state and prior history remain present, and the query acts
as identity on the complete external reference. These equations apply to every
subnormalized input, including arbitrary correlations between its blocks.

The token history is mathematical. The operand and all selected systems
remain charged in the unchanged context. Whole-program size is proved at
the caller using the complete stored circuit.
-/

namespace QuantumAlg.OracleModel.WordQuery

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {oracles : OracleModel} {ctx : RuntimeCtx .quantum} {tokenWidth arity : Nat}

private def storedWord {width : Nat}
    (input : CInputRef ctx (.unsignedWord width)) (store : Store ctx) : Fin (2 ^ width) :=
  ⟨(store.read input).toNat, (store.read input).toNat_lt⟩

private def readSource (store : Store ctx) :
    WordQuerySource oracles ctx tokenWidth → Fin (2 ^ tokenWidth)
  | .directWord _ input => storedWord input store
  | .residuePair (width := width) _ _ _ first second =>
      residuePairWordEquiv width (storedWord first store, storedWord second store)

variable (query : WordQuery oracles ctx tokenWidth arity)
    {gates : GateModel} {operations : ClassicalOpModel} {service : ClassicalOracleModel}
    {Reference : Register} {History : Type} [Fintype History]

/-- Read the actual declared operands and encode their logical record tag. -/
public def readWord (store : Store ctx) : Fin (2 ^ tokenWidth) :=
  readSource store query.source

/-- The direct stored operand retains its exact encoding, without a conversion. -/
public lemma wordQuery_readWord_value {queryType : oracles.Query = Fin (2 ^ tokenWidth)}
    {input : CInputRef ctx (.unsignedWord tokenWidth)}
    (sourceEq : query.source = .directWord queryType input) (store : Store ctx) :
    CShape.Value.unsignedWord (query.readWord store) = store.read input := by
  rw [readWord, sourceEq]
  cases stored : store.read input with
  | unsignedWord value => simp only [readSource, storedWord, stored, CShape.Value.toNat]

omit [Fintype History] in
/-- The paired tag decodes to the existing label when the two actual operands represent units. -/
public lemma wordQuery_read_residue_pair_label {modulus width : Nat} [NeZero modulus]
    (paired : WordQuery oracles ctx (width + width) arity)
    {queryType : oracles.Query = ((ZMod modulus)ˣ × (ZMod modulus)ˣ)}
    {coordinate : oracles.Coordinate}
    {uniform : ∀ token, oracles.coordinate token = coordinate}
    {first second : CInputRef ctx (.unsignedWord width)}
    (sourceEq : paired.source = .residuePair queryType coordinate uniform first second)
    (store : Store ctx) (generator target : (ZMod modulus)ˣ)
    (generatorEq : (store.read first).toNat = (generator : ZMod modulus).val)
    (targetEq : (store.read second).toNat = (target : ZMod modulus).val) :
    cast queryType (paired.label (paired.readWord store)) = (generator, target) := by
  rw [readWord, sourceEq]
  exact paired.wordQuery_residue_pair_label sourceEq (storedWord first store)
    (storedWord second store) generator target generatorEq targetEq

/-- The actual query operator is supplied solely by the original execution environment. -/
@[expose] public def localOperator
    (environment : (ExecutionModel.quantum gates oracles operations service).Environment)
    (store : Store ctx) : UnitaryOperator ctx.register :=
  (query.application (query.readWord store)).operator environment.quantum

/-- Keep the exact Store, service state and history alongside the actual operand word. -/
@[expose] public def record (entry : Store ctx × (service.HiddenState × History)) :
    Store ctx × (service.HiddenState × (History × Fin (2 ^ tokenWidth))) :=
  (entry.1, (entry.2.1, (entry.2.2, query.readWord entry.1)))

omit [Fintype History] in
/-- Recording the selected token never identifies two distinct complete input records. -/
public lemma wordQuery_record_injective :
    Function.Injective (query.record (service := service) (History := History)) := by
  intro left right same
  exact congrArg (fun value => (value.1, (value.2.1, value.2.2.1))) same

/-- Apply the one existing query to each actual classical block and record its word. -/
public def execute
    (environment : (ExecutionModel.quantum gates oracles operations service).Environment)
    (state : State ctx Reference (service.HiddenState × History)) :
    State ctx Reference (service.HiddenState × (History × Fin (2 ^ tokenWidth))) :=
  (state.applyUnitary fun entry =>
    UnitaryOperator.prodTensor (query.localOperator environment entry.1)
      (1 : UnitaryOperator Reference)).mapClassical query.record

/-- Arbitrary complete subnormalized inputs retain their total mass. -/
public lemma wordQuery_execute_mass
    (environment : (ExecutionModel.quantum gates oracles operations service).Environment)
    (state : State ctx Reference (service.HiddenState × History)) :
    (query.execute environment state).mass = state.mass :=
  (ExecutionState.mapClassical_mass _ _).trans (ExecutionState.applyUnitary_mass _ _)

/-- Each actual selected record retains its entire quantum and reference density block. -/
public lemma wordQuery_execute_chosen_block
    (environment : (ExecutionModel.quantum gates oracles operations service).Environment)
    (state : State ctx Reference (service.HiddenState × History))
    (entry : Store ctx × (service.HiddenState × History)) :
    (query.execute environment state).block (query.record entry) =
      DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor (query.localOperator environment entry.1)
          (1 : UnitaryOperator Reference)) (state.block entry) := by
  apply DensityOperator.ext
  change (∑ original, if query.record original = query.record entry then
    (DensityOperator.applyUnitary
      (UnitaryOperator.prodTensor (query.localOperator environment original.1)
        (1 : UnitaryOperator Reference)) (state.block original)).matrix else 0) = _
  simp only [(query.wordQuery_record_injective (service := service)
    (History := History)).eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A different recorded operand cannot occur with the same actual complete input label. -/
public lemma wordQuery_execute_wrong_word
    (environment : (ExecutionModel.quantum gates oracles operations service).Environment)
    (state : State ctx Reference (service.HiddenState × History))
    (entry : Store ctx × (service.HiddenState × History)) (word : Fin (2 ^ tokenWidth))
    (different : word ≠ query.readWord entry.1) :
    ((query.execute environment state).block
      (entry.1, (entry.2.1, (entry.2.2, word)))).matrix = 0 := by
  change (∑ original, if query.record original =
    (entry.1, (entry.2.1, (entry.2.2, word))) then _ else 0) = 0
  apply Finset.sum_eq_zero
  intro original _
  split
  next same =>
    have stores := congrArg
      (fun value : Store ctx × (service.HiddenState × (History × Fin (2 ^ tokenWidth))) =>
        value.1) same
    change original.1 = entry.1 at stores
    have words : query.readWord original.1 = word :=
      congrArg (fun value => value.2.2.2) same
    exact False.elim (different (words.symm.trans (congrArg query.readWord stores)))
  next => rfl

/-- Every output block uses its actual word, including impossible recorded paths. -/
lemma wordQuery_execute_block
    (environment : (ExecutionModel.quantum gates oracles operations service).Environment)
    (state : State ctx Reference (service.HiddenState × History))
    (entry : Store ctx × (service.HiddenState × History)) (word : Fin (2 ^ tokenWidth)) :
    (query.execute environment state).block (entry.1, (entry.2.1, (entry.2.2, word))) =
      if word = query.readWord entry.1 then
        DensityOperator.applyUnitary
          (UnitaryOperator.prodTensor (query.localOperator environment entry.1)
            (1 : UnitaryOperator Reference)) (state.block entry)
      else DensityOperator.zero _ := by
  by_cases same : word = query.readWord entry.1
  · subst word
    rw [ite_eq_left rfl]
    exact query.wordQuery_execute_chosen_block environment state entry
  · rw [ite_eq_right same]
    apply DensityOperator.ext
    exact query.wordQuery_execute_wrong_word environment state entry word same

/-- Every complete selected block has the same mass as its actual incoming block. -/
public lemma wordQuery_execute_chosen_mass
    (environment : (ExecutionModel.quantum gates oracles operations service).Environment)
    (state : State ctx Reference (service.HiddenState × History))
    (entry : Store ctx × (service.HiddenState × History)) :
    ((query.execute environment state).block (query.record entry)).mass =
      (state.block entry).mass := by
  rw [wordQuery_execute_chosen_block, DensityOperator.applyUnitary_mass]

omit [Fintype History] in
/-- Every original reference reads the same value in this actual complete record. -/
public lemma wordQuery_record_read (entry : Store ctx × (service.HiddenState × History))
    {shape : CShape} (input : CInputRef ctx shape) :
    (query.record entry).1.read input = entry.1.read input := rfl

/-- The single existing query occurrence determines its actual event trace. -/
@[expose] public def eventTrace (gates : GateModel) (operations : ClassicalOpModel)
    (service : ClassicalOracleModel) (word : Fin (2 ^ tokenWidth)) :
    List (Resource.Event (.quantum gates oracles operations service)) :=
  [.oracle (query.coordinate word)]

/-- This trace has precisely the coordinate of that same declaration-owned token. -/
public lemma wordQuery_eventTrace (word : Fin (2 ^ tokenWidth)) :
    query.eventTrace gates operations service word =
      [.oracle (oracles.coordinate (query.label word))] := by
  simp only [eventTrace, wordQuery_coordinate_label]

/-- A word selection makes exactly one ordinary query call. -/
public lemma wordQuery_eventTrace_length (word : Fin (2 ^ tokenWidth)) :
    (query.eventTrace gates operations service word).length = 1 := by
  rw [wordQuery_eventTrace]
  rfl

/-- Execution and the singleton trace interpret the same existing query occurrence. -/
public lemma wordQuery_localOperator_query
    (environment : (ExecutionModel.quantum gates oracles operations service).Environment)
    (store : Store ctx) :
    query.localOperator environment store =
      (UnitaryCircuit.query (gates := gates)
        (query.application (query.readWord store))).matrix environment.quantum :=
  (UnitaryCircuit.query_matrix environment.quantum
    (query.application (query.readWord store))).symm

end

end QuantumAlg.OracleModel.WordQuery
