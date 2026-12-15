/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Label
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Paid
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Target.Correctness
import all QuantumAlg.Core.Execution.Quantum.Query.Word.Execution

/-! # The original declared query on every canonical generator, including nonunits -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {N : Nat}
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef ctx (ParameterShape N)) (cells : StoredTarget.Cells ctx N)

/-- The actual stored modulus and a canonical generator suffice for the total original query. -/
def canonicalInputs (store : Store ctx) : Prop :=
  (store.read modulus).toNat = N ∧ (store.read (.first parameter)).toNat < N

private lemma readCanonicalPair (input : Input N) (before : Store ctx)
    (distinct : Function.Injective (StoredTarget.operandKey cells))
    (modulusFree : ∀ slot, StoredTarget.operandKey cells slot ∉ modulus.storageKeys)
    (canonical : canonicalInputs modulus parameter before) :
    let after := (paidQueryRecord wires modulus parameter cells before).1
    let query := descriptor wires (actualGenerator cells) (actualTarget cells)
    query.label (query.readWord after) =
      (parameterUnit (before.read parameter), parameterTarget (before.read parameter)) := by
  let _ : NeZero N := input.neZero
  let after := (StoredTarget.setupStepForOracle (paidOracle N) modulus parameter cells before).1
  let query := descriptor wires (actualGenerator cells) (actualTarget cells)
  let raw := (before.read (.first parameter)).toNat
  have values := StoredTarget.setupForOracle_values modulus parameter cells
    (paidOracle N) input distinct modulusFree before canonical.2 canonical.1
  have reduced : (after.read (actualGenerator cells)).toNat = raw % N :=
    values.generator.trans (Nat.mod_eq_of_lt canonical.2).symm
  change query.label (query.readWord after) = _
  have shape : query.source = .residuePair (modulus := N) rfl .groupOperation (fun _ => rfl)
      (actualGenerator cells) (actualTarget cells) := rfl
  rw [OracleModel.WordQuery.readWord, shape]
  let left := OracleModel.WordQuery.storedWord (actualGenerator cells) after
  let right := OracleModel.WordQuery.storedWord (actualTarget cells) after
  have exactLabel := OracleModel.WordQuery.residuePair_label_mod_power
    query shape left right raw (RSA.targetExponent N) reduced values.target
  exact exactLabel

private lemma canonicalQueryOperator (input : Input N) (environment : (model N).Environment)
    (distinct : Function.Injective (StoredTarget.operandKey cells))
    (modulusFree : ∀ slot, StoredTarget.operandKey cells slot ∉ modulus.storageKeys)
    (before : Store ctx) (canonical : canonicalInputs modulus parameter before) :
    let after := (paidQueryRecord wires modulus parameter cells before).1
    (descriptor wires (actualGenerator cells) (actualTarget cells)).localOperator environment
      after = originalOperator wires parameter environment before := by
  let after := (StoredTarget.setupStepForOracle (paidOracle N) modulus parameter cells before).1
  let generator := actualGenerator cells
  let target := actualTarget cells
  let query := descriptor wires generator target
  have actual := readCanonicalPair wires modulus parameter cells input before
    distinct modulusFree canonical
  change query.localOperator environment after = _
  unfold OracleModel.WordQuery.localOperator
  rw [application_eq]
  change (descriptor wires generator target).label (query.readWord after) = _ at actual
  rw [actual]
  change _ = ((ShortDLP.declaredCircuit AlgorithmGate.model N (Native.parameters N)
    (parameterUnit (before.read parameter)) (parameterTarget (before.read parameter))).embed
      (bankEmbedding wires)).matrix environment.quantum
  rw [UnitaryCircuit.embed_matrix, ShortDLP.declaredCircuit, UnitaryCircuit.query_matrix,
    OracleModel.Application.queryApplication_onPlacement_operator]
  rfl

/-- Actual paid preparation and query preserve the original operator for every canonical input. -/
lemma paidQuery_canonicalStoreUnitaryRecord (input : Input N)
    (environment : (model N).Environment)
    (distinct : Function.Injective (StoredTarget.operandKey cells))
    (modulusFree : ∀ slot, StoredTarget.operandKey cells slot ∉ modulus.storageKeys) :
    Circuit.HasStoreUnitaryRecordOn (canonicalInputs modulus parameter)
      (paidQuery wires modulus parameter cells) (paidQueryRecord wires modulus parameter cells)
      (originalOperator wires parameter environment) environment := by
  let setup := StoredTarget.setupForOracle (paidOracle N) modulus parameter cells
  let preparation := StoredTarget.setupStepForOracle (paidOracle N) modulus parameter cells
  let query := invoke wires (actualGenerator cells) (actualTarget cells)
  let descriptor := descriptor wires (actualGenerator cells) (actualTarget cells)
  let queryRecord : Store ctx → Store ctx × query.Path := fun store =>
    (store, descriptor.readWord store)
  let queryOp := descriptor.localOperator environment
  have prepared := Circuit.HasStoreUnitaryRecordOn.of_classical
    (canonicalInputs modulus parameter) setup preparation environment
    (fun reference {_} _ state =>
      StoredTarget.setupForOracle_execute modulus parameter cells
        (paidOracle N) environment reference state)
  have invoked : Circuit.HasStoreUnitaryRecordOn (fun _ => True) query queryRecord queryOp
      environment := by
    intro reference history _ state _
    unfold Circuit.ExecutesStoreUnitaryRecord
    apply (Circuit.execute_wordQuery descriptor environment reference state).trans
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  have finished := Circuit.HasStoreUnitaryRecordOn.seq setup query preparation queryRecord
    (fun _ => 1) queryOp environment (canonicalInputs modulus parameter)
    (fun _ => True) prepared invoked (fun _ _ => trivial)
  refine finished.congr_operator (fun before canonical => ?_)
  rw [mul_one]
  exact canonicalQueryOperator wires modulus parameter cells input environment
    distinct modulusFree before canonical

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
