/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Selected
public import QuantumAlg.Components.Gates.ClassicalMask.Selector.Form
public import QuantumAlg.Components.Gates.SingleQubit.Embedding
public import QuantumAlg.Core.Execution.Context.Embedding.References
import all QuantumAlg.Components.Gates.ClassicalMask.Selected
import all QuantumAlg.Components.Gates.ClassicalMask.Selector
import all QuantumAlg.Components.Gates.ClassicalMask.Selector.Form
import all QuantumAlg.Components.Gates.SingleQubit.Embedding
import all QuantumAlg.Core.Execution.Context.Embedding.References
import all QuantumAlg.Core.Base.Tensor.Reference
import all QuantumAlg.Core.Base.Tensor.Certified
import all QuantumAlg.Core.Base.Control.Operator

/-!
# Physical operators of selected leaves and their existing tree lifts

The same context lift preserves identity and ordered multiplication. A real
stored-bit leaf is the native X or identity at its actual caller position,
selected by its actual placed input reference. These are operator laws for
the existing tree, not another circuit representation or execution engine.
-/

namespace QuantumAlg.Gate.ClassicalMask.Tree

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {localCtx caller : RuntimeCtx .quantum}

private lemma liftSelectedOperator_one (placement : ContextEmbedding localCtx caller) :
    liftSelectedOperator placement (1 : UnitaryOperator localCtx.register) = 1 := by
  have tensorIdentity : UnitaryOperator.prodTensor (1 : UnitaryOperator localCtx.register)
      (1 : UnitaryOperator placement.frame.register) = 1 := by
    apply Subtype.ext
    rw [unitaryOperator_prodTensor_identity]
    change Matrix.kroneckerMap (fun left right : ℂ => left * right)
      (1 : HilbertOperator localCtx.register) (1 : HilbertOperator placement.frame.register) = 1
    exact Matrix.one_kronecker_one
  unfold liftSelectedOperator
  rw [tensorIdentity]
  apply Subtype.ext
  change Matrix.reindex placement.basis.symm placement.basis.symm
    (1 : HilbertOperator (Register.prod localCtx.register placement.frame.register)) = 1
  exact Matrix.submatrix_one_equiv placement.basis

private lemma liftSelectedOperator_mul (placement : ContextEmbedding localCtx caller)
    (first second : UnitaryOperator localCtx.register) :
    liftSelectedOperator placement (first * second) =
      liftSelectedOperator placement first * liftSelectedOperator placement second := by
  unfold liftSelectedOperator
  rw [← selected_reference_product first second]
  apply Subtype.ext
  change Matrix.reindex placement.basis.symm placement.basis.symm
    ((UnitaryOperator.prodTensor first (1 : UnitaryOperator placement.frame.register) :
        HilbertOperator (Register.prod localCtx.register placement.frame.register)) *
      (UnitaryOperator.prodTensor second (1 : UnitaryOperator placement.frame.register) :
        HilbertOperator (Register.prod localCtx.register placement.frame.register))) = _
  simp only [Matrix.reindex_apply]
  exact (Matrix.submatrix_mul_equiv _ _ placement.basis placement.basis placement.basis).symm

private lemma liftSelectedOperator_foldl (placement : ContextEmbedding localCtx caller)
    (operators : List (UnitaryOperator localCtx.register))
    (initial : UnitaryOperator localCtx.register) :
    liftSelectedOperator placement
        (operators.foldl (fun accumulated next => next * accumulated) initial) =
      (operators.map (liftSelectedOperator placement)).foldl
        (fun accumulated next => next * accumulated) (liftSelectedOperator placement initial) := by
  induction operators generalizing initial with
  | nil => rfl
  | cons next rest ih =>
      simp only [List.foldl_cons, List.map_cons]
      rw [ih, liftSelectedOperator_mul]

private lemma liftSelectedOperator_orderedProduct (placement : ContextEmbedding localCtx caller)
    (operators : List (UnitaryOperator localCtx.register)) :
    liftSelectedOperator placement
        (operators.foldl (fun accumulated next => next * accumulated) 1) =
      (operators.map (liftSelectedOperator placement)).foldl
        (fun accumulated next => next * accumulated) 1 := by
  rw [liftSelectedOperator_foldl, liftSelectedOperator_one]

private lemma selectedOperator_pair_lift
    {left right : RuntimeCtx .quantum} (separate : RuntimeCtx.StorageDisjoint left right)
    (first : Tree left) (second : Tree right)
    (placement : ContextEmbedding (left.disjointUnion right separate) caller)
    {oracles : OracleModel} (environment : oracles.Interpretation)
    (store : Store (left.disjointUnion right separate)) :
    liftSelectedOperator placement
        (selectedOperator environment (.pair separate first second) store) =
      liftSelectedOperator placement
        (liftSelectedOperator (ContextEmbedding.alongUnionRight left right separate)
          (selectedOperator environment second
            ((ContextEmbedding.alongUnionRight left right separate).store store).1)) *
        liftSelectedOperator placement
          (liftSelectedOperator (ContextEmbedding.alongUnion left right separate)
            (selectedOperator environment first
              ((ContextEmbedding.alongUnion left right separate).store store).1)) := by
  exact liftSelectedOperator_mul placement _ _

/-- Either actual stored operand lifts to the native X or identity at its real caller position,
reading the same placed classical operand and retaining the whole physical complement. -/
public lemma parallelMaskTree_embedded_form_operator
    (placement : ContextEmbedding localCtx caller) (form : Selector.Form)
    (input : CInputRef localCtx form.shape)
    (wire : Fin localCtx.systemCount) (qubit : (localCtx.quantumLayout.wire wire).dimension = 2)
    (oracles : OracleModel) (environment : oracles.Interpretation) (store : Store caller) :
    UnitaryOperator.reindex placement.basis.symm
        (UnitaryOperator.prodTensor
          (selectedOperator environment (.leaf (form.select input) wire qubit)
            (placement.store store).1)
          (1 : UnitaryOperator placement.frame.register)) =
      if form.test (store.read (placement.input input)) then
        (Gate.singleQubitAt caller.quantumLayout oracles Gate.XOp (placement.position wire)
          ((placement.contextEmbedding_position_dimension wire).trans qubit)).matrix environment
      else 1 := by
  have read : ((placement.store store).1).read input =
      store.read (placement.input input) := by
    have actual := placement.contextEmbedding_input_read
      (placement.store store).1 (placement.store store).2 input
    rw [Equiv.symm_apply_apply] at actual
    exact actual.symm
  simp only [selectedOperator, Selector.Form.select_isSet]
  change liftSelectedOperator placement
    ((if form.test (((placement.store store).1).read input) then
      Gate.singleQubitAt localCtx.quantumLayout oracles Gate.XOp wire qubit
      else UnitaryCircuit.identity AlgorithmGate.model oracles localCtx.quantumLayout).matrix
        environment) = _
  rw [read]
  split_ifs
  · exact Gate.singleQubitAt_contextEmbedding_matrix placement oracles Gate.XOp
      wire qubit environment
  · exact liftSelectedOperator_one placement


/-- Either actual stored operand lifts to the native gate or identity at its real caller position,
reading the same placed classical operand and retaining the whole physical complement. -/
lemma embeddedFormOperatorWith (gate : UnitaryOperator (Qubits 1))
    (placement : ContextEmbedding localCtx caller) (form : Selector.Form)
    (input : CInputRef localCtx form.shape)
    (wire : Fin localCtx.systemCount) (qubit : (localCtx.quantumLayout.wire wire).dimension = 2)
    (oracles : OracleModel) (environment : oracles.Interpretation) (store : Store caller) :
    UnitaryOperator.reindex placement.basis.symm
        (UnitaryOperator.prodTensor
          (selectedOperatorWith gate environment (.leaf (form.select input) wire qubit)
            (placement.store store).1)
          (1 : UnitaryOperator placement.frame.register)) =
      if form.test (store.read (placement.input input)) then
        (Gate.singleQubitAt caller.quantumLayout oracles gate (placement.position wire)
          ((placement.contextEmbedding_position_dimension wire).trans qubit)).matrix environment
      else 1 := by
  have read : ((placement.store store).1).read input =
      store.read (placement.input input) := by
    have actual := placement.contextEmbedding_input_read
      (placement.store store).1 (placement.store store).2 input
    rw [Equiv.symm_apply_apply] at actual
    exact actual.symm
  simp only [selectedOperatorWith, Selector.Form.select_isSet]
  change liftSelectedOperator placement
    ((if form.test (((placement.store store).1).read input) then
      Gate.singleQubitAt localCtx.quantumLayout oracles gate wire qubit
      else UnitaryCircuit.identity AlgorithmGate.model oracles localCtx.quantumLayout).matrix
        environment) = _
  rw [read]
  split_ifs
  · exact Gate.singleQubitAt_contextEmbedding_matrix placement oracles gate
      wire qubit environment
  · exact liftSelectedOperator_one placement


/-- The actual stored-bit leaf lifts to the native X or identity at its real caller position,
reading the same placed classical operand and retaining the whole physical complement. -/
public lemma parallelMaskTree_embedded_leaf_operator
    (placement : ContextEmbedding localCtx caller) (input : CInputRef localCtx .bit)
    (wire : Fin localCtx.systemCount) (qubit : (localCtx.quantumLayout.wire wire).dimension = 2)
    (oracles : OracleModel) (environment : oracles.Interpretation) (store : Store caller) :
    UnitaryOperator.reindex placement.basis.symm
        (UnitaryOperator.prodTensor
          (selectedOperator environment (.leaf (.bit input) wire qubit) (placement.store store).1)
          (1 : UnitaryOperator placement.frame.register)) =
      if (store.read (placement.input input)).toBool then
        (Gate.singleQubitAt caller.quantumLayout oracles Gate.XOp (placement.position wire)
          ((placement.contextEmbedding_position_dimension wire).trans qubit)).matrix environment
      else 1 :=
  parallelMaskTree_embedded_form_operator placement .bit input wire qubit
    oracles environment store


end

end QuantumAlg.Gate.ClassicalMask.Tree
