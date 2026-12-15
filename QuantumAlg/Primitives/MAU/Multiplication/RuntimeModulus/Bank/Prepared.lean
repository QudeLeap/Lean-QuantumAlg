/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.RuntimeModulus.Bank
import all QuantumAlg.Core.Execution.Owned.Qubit.Prefix.Coordinates
import all QuantumAlg.Core.Execution.Prepared.Unitary
import all QuantumAlg.Core.Execution.Prepared.BasisSupport
import all QuantumAlg.Components.Encoded.Circuit.Placement
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Execution.Trace.Boundary
import all QuantumAlg.Util.FinPow.BinaryBasis.Zero

/-!
# One actual paid history-bank preparation and the complete native product

Only the history bank is freshly prepared. The original modulus, operands,
quantum multiplier and arbitrary dirty work are supplied quantum input. The
existing reduction flag retains its explicit clean-input promise. The post
context keeps the entire bank, now restored to zero on canonical inputs;
no quantum-release instruction or free erasure is assumed.
-/

namespace QuantumAlg.MAU.Multiplication.RuntimeModulus.Bank.Prepared

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec BinaryLabelEncoding

local instance {A : Type} : DecidableEq A := Classical.decEq A

abbrev freshWidth (n count : Nat) : Nat := (historyEncoding n count).width

abbrev originalWidth (n count : Nat) : Nat := (inputEncoding n count).width

abbrev pre (n count : Nat) : RuntimeCtx .quantum :=
  OwnedQubitPrefix.pre (freshWidth n count) (originalWidth n count)

abbrev post (n count : Nat) : RuntimeCtx .quantum :=
  OwnedQubitPrefix.post (freshWidth n count) (originalWidth n count)

private lemma sameWires (n count : Nat) :
    (QubitLayout.canonical (freshWidth n count + originalWidth n count)).toQuantum.wires =
      (post n count).quantumLayout.wires :=
  OwnedQubitPrefix.post_canonical_wires (freshWidth n count) (originalWidth n count)

def nativeAt (n count : Nat) :
    UnitaryCircuit AlgorithmGate.model .empty (post n count).quantumLayout :=
  unitaryOfEqualWires
    (QubitLayout.canonical (freshWidth n count + originalWidth n count)).toQuantum
    (post n count).quantumLayout (sameWires n count)
    (programList (QubitLayout.canonical _) .empty (Bank.gates n count))

/-- Preparation is an actual allocation instruction; all of its post systems remain live. -/
def code (n count : Nat) (operations : ClassicalOpModel := .empty)
    (services : ClassicalOracleModel := .empty) :
    Circuit (.quantum AlgorithmGate.model .empty operations services)
      (pre n count) (post n count) :=
  .seq (OwnedQubitPrefix.prepareCode AlgorithmGate.model .empty (freshWidth n count)
    (originalWidth n count) operations services) (.unitary (nativeAt n count))

/-- The post operator is exactly the placed actual native list in the same physical coordinates. -/
lemma nativeAt_matrix (n count : Nat) (environment : OracleModel.empty.Interpretation) :
    (nativeAt n count).matrix environment =
      UnitaryOperator.reindex
        (basisOfEqualWires
          (QubitLayout.canonical (freshWidth n count + originalWidth n count)).toQuantum
          (post n count).quantumLayout (sameWires n count))
        ((programList (QubitLayout.canonical _) .empty (Bank.gates n count)).matrix environment) :=
  unitaryOfEqualWires_matrix _ _ _ environment _

/-- The full phase-correct primitive list acts on every complete bank/input label. -/
lemma nativeList_realizes (n count : Nat) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (.prod (historyEncoding n count) (inputEncoding n count))
      (programList (QubitLayout.canonical _) .empty (Bank.gates n count)) environment
      (stepList (Bank.gates n count)) :=
  realizesList (QubitLayout.canonical _) .empty (Bank.gates n count) environment

/-- This same physical primitive list returns the product ket with every bank word restored. -/
lemma nativeList_product (n count : Nat) (environment : OracleModel.empty.Interpretation)
    (p a b : Word n) (borrowed : Bool) (saved : Saved count)
    (ha : a.val < p.val) (hb : b.val < p.val) (padded : 2 * p.val ≤ 2 ^ n) :
    (programList (QubitLayout.canonical _) .empty (Bank.gates n count)).applyNormalized environment
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
          ((BinaryLabelEncoding.prod (historyEncoding n count) (inputEncoding n count)).encode
            (zeroHistory n count, inputSeed n count ((p, ((a, b), false)), borrowed) saved)))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((BinaryLabelEncoding.prod (historyEncoding n count) (inputEncoding n count)).encode
          (zeroHistory n count, inputSeed n count
            ((p, ((a, productWord p a b (by omega) (savedValue count saved)), false)), borrowed)
            saved))) := by
  exact ((nativeList_realizes n count environment).apply_encoded_ket _).trans
    (congrArg (fun state => NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
      ((BinaryLabelEncoding.prod (historyEncoding n count) (inputEncoding n count)).encode state)))
      (Bank.canonical_product n count p a b borrowed saved ha hb padded))

/-- The paid wrapper's actual post operator has the same complete product basis action. -/
lemma nativeAt_product (n count : Nat) (environment : OracleModel.empty.Interpretation)
    (p a b : Word n) (borrowed : Bool) (saved : Saved count)
    (ha : a.val < p.val) (hb : b.val < p.val) (padded : 2 * p.val ≤ 2 ^ n) :
    ((nativeAt n count).matrix environment).applyVec
      (NormalizedVector.ket
        (basisOfEqualWires
          (QubitLayout.canonical (freshWidth n count + originalWidth n count)).toQuantum
          (post n count).quantumLayout (sameWires n count)
          ((QubitLayout.canonical _).basisEquiv.symm
            ((BinaryLabelEncoding.prod (historyEncoding n count) (inputEncoding n count)).encode
              (zeroHistory n count, inputSeed n count
                ((p, ((a, b), false)), borrowed) saved))))).vec =
      (NormalizedVector.ket
        (basisOfEqualWires
          (QubitLayout.canonical (freshWidth n count + originalWidth n count)).toQuantum
          (post n count).quantumLayout (sameWires n count)
          ((QubitLayout.canonical _).basisEquiv.symm
            ((BinaryLabelEncoding.prod (historyEncoding n count) (inputEncoding n count)).encode
              (zeroHistory n count, inputSeed n count
                ((p, ((a, productWord p a b (by omega) (savedValue count saved)), false)), borrowed)
                saved))))).vec :=
  UnitaryCircuit.equalWires_apply_encoded_ket_of_eq
    (encoding := BinaryLabelEncoding.prod (historyEncoding n count) (inputEncoding n count))
    (physical := QubitLayout.canonical (freshWidth n count + originalWidth n count))
    (post n count).quantumLayout (sameWires n count)
    (programList (QubitLayout.canonical _) .empty (Bank.gates n count)) environment _ _
    (nativeList_product n count environment p a b borrowed saved ha hb padded)

/-- Actual allocation tensor coordinates equal the zero-bank and original complete input labels. -/
lemma prepared_seed_coordinates (n count : Nat) (input : Inputs n count) :
    OwnedQubitPrefix.canonicalBasisEquiv (freshWidth n count) (originalWidth n count)
      (OwnedQubitPrefix.assembly (freshWidth n count) (originalWidth n count)
        ((OwnedQubitPrefix.prefixLayout (freshWidth n count)).toQuantumLayout.zeroLabel,
          (OwnedQubitPrefix.inputBasisEquiv (freshWidth n count) (originalWidth n count)).symm
            ((inputEncoding n count).encode input))) =
      (BinaryLabelEncoding.prod (historyEncoding n count) (inputEncoding n count)).encode
        (zeroHistory n count, input) := by
  erw [OwnedQubitPrefix.canonicalBasisEquiv_assembly, Equiv.apply_symm_apply]
  change prodEquiv ((BinaryBasis.bigEndianEquiv _)
    (fun _ => (0 : Fin 2)), (inputEncoding n count).encode input) = _
  rw [BinaryBasis.bigEndianEquiv_zero]
  have zero : (historyEncoding n count).encode (zeroHistory n count) =
      (0 : Fin (2 ^ (historyEncoding n count).width)) := by
    apply Fin.ext
    exact zeroHistory_encoding n count
  change prodEquiv (0, (inputEncoding n count).encode input) =
    prodEquiv ((historyEncoding n count).encode (zeroHistory n count),
      (inputEncoding n count).encode input)
  rw [zero]

/-- The actual allocation label is the exact physical label used by the native post operator. -/
lemma prepared_label (n count : Nat) (input : Inputs n count) :
    basisOfEqualWires
        (QubitLayout.canonical (freshWidth n count + originalWidth n count)).toQuantum
        (post n count).quantumLayout (sameWires n count)
        ((QubitLayout.canonical _).basisEquiv.symm
          ((BinaryLabelEncoding.prod (historyEncoding n count) (inputEncoding n count)).encode
            (zeroHistory n count, input))) =
      OwnedQubitPrefix.assembly (freshWidth n count) (originalWidth n count)
        ((OwnedQubitPrefix.prefixLayout (freshWidth n count)).toQuantumLayout.zeroLabel,
          (OwnedQubitPrefix.inputBasisEquiv (freshWidth n count) (originalWidth n count)).symm
            ((inputEncoding n count).encode input)) := by
  apply (OwnedQubitPrefix.canonicalBasisEquiv _ _).injective
  rw [prepared_seed_coordinates]
  change (QubitLayout.canonical _).basisEquiv
    ((basisOfEqualWires _ _ (sameWires n count)).symm
      (basisOfEqualWires _ _ (sameWires n count)
        ((QubitLayout.canonical _).basisEquiv.symm _))) = _
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- The actual paid tensor coordinates have the proved post-operator product action. -/
lemma nativeAt_prepared_product (n count : Nat) (environment : OracleModel.empty.Interpretation)
    (p a b : Word n) (borrowed : Bool) (saved : Saved count)
    (ha : a.val < p.val) (hb : b.val < p.val) (padded : 2 * p.val ≤ 2 ^ n) :
    ((nativeAt n count).matrix environment).applyVec
      (NormalizedVector.ket
        (OwnedQubitPrefix.assembly (freshWidth n count) (originalWidth n count)
          ((OwnedQubitPrefix.prefixLayout (freshWidth n count)).toQuantumLayout.zeroLabel,
            (OwnedQubitPrefix.inputBasisEquiv (freshWidth n count) (originalWidth n count)).symm
              ((inputEncoding n count).encode
                (inputSeed n count ((p, ((a, b), false)), borrowed) saved))))).vec =
      (NormalizedVector.ket
        (OwnedQubitPrefix.assembly (freshWidth n count) (originalWidth n count)
          ((OwnedQubitPrefix.prefixLayout (freshWidth n count)).toQuantumLayout.zeroLabel,
            (OwnedQubitPrefix.inputBasisEquiv (freshWidth n count) (originalWidth n count)).symm
              ((inputEncoding n count).encode
                (inputSeed n count
                  ((p, ((a, productWord p a b (by omega) (savedValue count saved)), false)),
                    borrowed)
                  saved))))).vec := by
  have action := nativeAt_product n count environment p a b borrowed saved ha hb padded
  erw [prepared_label, prepared_label] at action
  exact action

/-- Full CQ state immediately after the actual paid zero preparation. -/
def preparedState (n count : Nat) {services : ClassicalOracleModel}
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (pre n count) Reference (services.HiddenState × History)) :
    State (post n count) Reference (services.HiddenState × (History × Unit)) :=
  (state.prepare ⟨0⟩ (OwnedQubitPrefix.prefixLayout (freshWidth n count)).toQuantumLayout
    (OwnedQubitPrefix.prefix_fresh (freshWidth n count) (originalWidth n count))
    (OwnedQubitPrefix.prefix_disjoint (freshWidth n count) (originalWidth n count))
    (BasisPreparation.zero _)).mapHistory
      (fun record => (record.1.1, (record.1.2, record.2)))

/-- The real allocation instruction produces the stated complete correlated prepared state. -/
lemma prepareCode_execute (n count : Nat) (operations : ClassicalOpModel)
    (services : ClassicalOracleModel)
    (environment :
      (ExecutionModel.quantum AlgorithmGate.model .empty operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (pre n count) Reference (services.HiddenState × History)) :
    (OwnedQubitPrefix.prepareCode AlgorithmGate.model .empty (freshWidth n count)
      (originalWidth n count) operations services).execute environment Reference state =
        preparedState (services := services) n count state :=
  Circuit.execute_prepareZero environment state ⟨0⟩
    (OwnedQubitPrefix.prefixLayout (freshWidth n count)).toQuantumLayout
    (OwnedQubitPrefix.prefix_fresh (freshWidth n count) (originalWidth n count))
    (OwnedQubitPrefix.prefix_disjoint (freshWidth n count) (originalWidth n count))

/-- Abstract context composition avoids normalizing the concrete encoded register. -/
private lemma prepare_then_unitary {ctx : RuntimeCtx .quantum} {systemCount : Nat}
    (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (key : StorageKey) (layout : QuantumLayout systemCount) (fresh : key ∉ ctx.keys)
    (disjoint : List.Disjoint layout.identities ctx.physicalIdx)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (ctx.addOwnedLayout key layout fresh disjoint).quantumLayout)
    (environment :
      (ExecutionModel.quantum AlgorithmGate.model .empty operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    ((Circuit.prepareZero (gates := AlgorithmGate.model) (oracles := .empty)
      (operations := operations) (classicalOracles := services) ctx key layout fresh disjoint).seq
        (Circuit.unitary body)).execute environment Reference state =
      State.mapHistory
        (((State.mapHistory (state.prepare key layout fresh disjoint (BasisPreparation.zero layout))
          (fun record => (record.1.1, (record.1.2, record.2)))).applyUnitary
            (fun _ => UnitaryOperator.prodTensor (body.matrix environment.quantum)
              (1 : UnitaryOperator Reference))).mapClassical
                (fun entry => (entry.1, (entry.2.1, (entry.2.2, ())))))
        (fun history => (history.1, (history.2.1.1, (history.2.1.2, history.2.2)))) := by
  rw [Circuit.execute_seq]
  erw [Circuit.execute_unitary, Circuit.execute_prepareZero]
  dsimp only [State.mapHistory]
  simp only [ExecutionState.executionState_mapClassical_comp_instances]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Complete CQ evolution includes this same actual paid allocation and native product. -/
lemma code_execute (n count : Nat) (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (environment :
      (ExecutionModel.quantum AlgorithmGate.model .empty operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (pre n count) Reference (services.HiddenState × History)) :
    (code n count operations services).execute environment Reference state =
      State.mapHistory
        (((preparedState (services := services) n count state).applyUnitary
          (fun _ => UnitaryOperator.prodTensor ((nativeAt n count).matrix environment.quantum)
            (1 : UnitaryOperator Reference))).mapClassical
              (fun entry => (entry.1, (entry.2.1, (entry.2.2, ())))))
        (fun history => (history.1, (history.2.1.1, (history.2.1.2, history.2.2)))) :=
  prepare_then_unitary (ctx := pre n count) (systemCount := freshWidth n count)
    operations services ⟨0⟩
    (OwnedQubitPrefix.prefixLayout (freshWidth n count)).toQuantumLayout
    (OwnedQubitPrefix.prefix_fresh (freshWidth n count) (originalWidth n count))
    (OwnedQubitPrefix.prefix_disjoint (freshWidth n count) (originalWidth n count))
    (nativeAt n count) environment Reference state

/-- Every actual bank qubit pays a preparation event; an empty bank has no such event. -/
lemma eventTrace (n count : Nat) (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (path : (code n count operations services).Path) :
    (code n count operations services).eventTrace path =
      List.replicate (freshWidth n count)
        (.preparation (model := .quantum AlgorithmGate.model .empty operations services)
          (2 : ℕ+)) ++
      (nativeAt n count).eventTrace operations services := by
  change (OwnedQubitPrefix.prepareCode AlgorithmGate.model .empty (freshWidth n count)
    (originalWidth n count) operations services).eventTrace path.1 ++ _ = _
  erw [OwnedQubitPrefix.prepareCode_events]
  rfl

lemma visitedContexts (n count : Nat) (operations : ClassicalOpModel)
    (services : ClassicalOracleModel)
    (path : (code n count operations services).Path) :
    (code n count operations services).visitedContexts path =
      [pre n count, post n count, post n count] := rfl

/-- The actual dependency tree retains parallel preparation before the serial native list. -/
lemma eventDepth (n count : Nat) (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (path : (code n count operations services).Path) :
    (code n count operations services).eventDepth path =
      DepthExpr.seq
        (ZeroPreparation.eventDepth AlgorithmGate.model .empty
          (OwnedQubitPrefix.prefixLayout (freshWidth n count)).toQuantumLayout operations services)
        ((nativeAt n count).eventDepth operations services) := rfl

lemma resourcePool (n count : Nat) (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (path : (code n count operations services).Path) :
    (code n count operations services).resourcePool path =
      freshWidth n count • ResourcePool.singleton
        (model := .quantum AlgorithmGate.model .empty operations services) (.preparation (2 : ℕ+)) +
      (nativeAt n count).eventCost operations services := by
  rw [Circuit.resourcePool, eventTrace, ResourcePool.ofList_append,
    ResourcePool.ofList_replicate]
  rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost (nativeAt n count) operations services]
  rfl

private lemma pre_resident_le_post (n count : Nat) :
    (pre n count).residentSpace ≤ (post n count).residentSpace := by
  intro axis
  change (pre n count).residentSpace axis ≤
    SpacePool.ofQuantumLayout
      (OwnedQubitPrefix.prefixLayout (freshWidth n count)).toQuantumLayout axis +
        (pre n count).residentSpace axis
  omega

private lemma pre_auxiliary_le_post (n count : Nat) :
    (pre n count).auxiliarySpace ≤ (post n count).auxiliarySpace := by
  intro axis
  change (pre n count).auxiliarySpace axis ≤
    SpacePool.ofQuantumLayout
      (OwnedQubitPrefix.prefixLayout (freshWidth n count)).toQuantumLayout axis +
        (pre n count).auxiliarySpace axis
  omega

/-- The actual retained bank contributes to the complete resident peak on every path. -/
lemma peakResidentSpace (n count : Nat) (operations : ClassicalOpModel)
    (services : ClassicalOracleModel) (path : (code n count operations services).Path) :
    (code n count operations services).peakResidentSpace path = (post n count).residentSpace := by
  apply le_antisymm
  · apply Circuit.peakResidentSpace_le_of_visited
    intro frame present
    rw [visitedContexts] at present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl
    · exact pre_resident_le_post n count
    · exact le_rfl
    · exact le_rfl
  · exact Circuit.output_residentSpace_le_peak _ path

/-- All newly owned bank systems remain charged to auxiliary space in the post context. -/
lemma peakAuxiliarySpace (n count : Nat) (operations : ClassicalOpModel)
    (services : ClassicalOracleModel) (path : (code n count operations services).Path) :
    (code n count operations services).peakAuxiliarySpace path = (post n count).auxiliarySpace := by
  apply le_antisymm
  · apply Circuit.peakAuxiliarySpace_le_of_visited
    intro frame present
    rw [visitedContexts] at present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl
    · exact pre_auxiliary_le_post n count
    · exact le_rfl
    · exact le_rfl
  · exact Circuit.output_auxiliarySpace_le_peak _ path

lemma prepared_widths (n count : Nat) :
    freshWidth n count = count * n ∧ originalWidth n count = 3 * n + 2 + count * 2 :=
  ⟨history_width n count, input_width n count⟩

/-- The bank is retained in the output, with every real physical qubit still owned and live. -/
lemma post_physicalIdx (n count : Nat) :
    (post n count).physicalIdx = List.range (freshWidth n count + originalWidth n count) :=
  OwnedQubitPrefix.post_physicalIdx _ _

end

end QuantumAlg.MAU.Multiplication.RuntimeModulus.Bank.Prepared
