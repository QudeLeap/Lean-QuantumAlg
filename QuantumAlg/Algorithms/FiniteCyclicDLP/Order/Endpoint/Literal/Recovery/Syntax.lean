/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Lean.Elab.Term
public meta import Lean.Elab.SyntheticMVars
public meta import Lean.Meta.Tactic.Simp
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Literal.Recovery
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Recovery.Native.Power.Resources
import all QuantumAlg.Util.Classical.NumberTheory.Extended.ExactWidth

/-! # Literal expansion of the original all-order recovery allowance -/

namespace QuantumAlg.FiniteCyclicDLP.OrderEndpoint

open Execution ClassicalRoutines
open ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Native
open ClassicalRoutines.NumberTheory.Checked.SignedReduction
open ClassicalRoutines.NumberTheory.Checked.SignedReduction.Native

universe u

private lemma ordered_word_coordinate {G : Type u} [Group G] [Fintype G]
    (source : KnownOrderProblem G) (label : Resource.ClassicalOpLabel) :
    BitWord.selectedCoordinate (execution := OrderExecution.model source) label = label := rfl

open Lean Meta Elab Term

public meta section

private def recoveryDefinitions : Array Name := #[
  ``recoveryWidthBudget, ``rawRecoveryWidthBudget,
  ``FiniteCyclicDLP.Trivial.Native.zeroEvents,
  ``OrderRecovery.Native.powerCheckEnvelope, ``OrderRecovery.Native.powerSiteEnvelope,
  ``OrderRecovery.Native.resetEvent, ``OrderRecovery.Native.groupOperationEvent,
  ``OrderRecovery.Native.equalityTestEvent, ``OrderRecovery.Native.acceptanceEvents,
  ``FirstAccepted.nativeEnvelope, ``FirstAccepted.decisionEvents, ``FirstAccepted.copyEvents,
  ``ConstantWord.envelope, ``ConstantWord.bitEnvelope, ``ConstantWord.shiftEvent,
  ``ConstantWord.incrementEvent]

private def decodingDefinitions : Array Name := #[
  ``measuredDecodeEnvelope, ``measuredPackEvent, ``TerminalDecode.envelope,
  ``TerminalDecode.bitEnvelope, ``TerminalDecode.shiftEvent, ``TerminalDecode.incrementEvent,
  ``Word.Split.splitTrace, ``Word.Split.shiftTrace,
  ``preparationSeedEvents, ``Word.PowerOfTwo.shiftTrace, ``scaleBodyEvents,
  ``preparationFinalEnvelope, ``negateEvents, ``selectedExposureEvents, ``exposureCopyEvents,
  ``FiniteCyclicDLP.NormalizedRecovery.Native.recoveryEvents]

private def arithmeticDefinitions : Array Name := #[
  ``NumberTheory.Checked.Native.checkedSelectionEnvelope,
  ``NumberTheory.Checked.Native.checkedDecisionEvents,
  ``NumberTheory.XGCD.Native.rawEnvelope, ``NumberTheory.XGCD.Native.initializationEvents,
  ``NumberTheory.XGCD.Native.activeEvents, ``NumberTheory.XGCD.Native.rawOutputEvents,
  ``NumberTheory.XGCD.coefficientUpdateEvents, ``ClassicalAlgorithms.NumberTheory.Euclid.gcdFuel,
  ``signedReductionEnvelope, ``signedWidth, ``xgcdWidth, ``signClassificationEvents,
  ``signedMagnitudeEvents, ``finalCorrectionEvents, ``negativeCorrectionEvents,
  ``Modular.Reduce.Native.reductionEvents]

private def recoveryRewrites : Array Name := #[
  ``ResourcePool.ofList_append, ``ResourcePool.ofList_replicate,
  ``ResourcePool.ofList_cons, ``ResourcePool.ofList_nil, ``List.map_cons,
  ``List.map_nil, ``List.nil_append, ``List.cons_append, ``eq_self, ``Bool.false_eq_true,
  ``ite_true, ``ite_false, ``ordered_word_coordinate,
  ``ClassicalAlgorithms.NumberTheory.XGCD.executionCoefficientWidth_eq]

/-- Input only the explicit mathematical source dimensions and emit the kernel-checked ledger. -/
elab "orderedDLPRecoveryField% " kind:ident source:term:max width:term:max count:term:max :
    term => withoutExporting do
  let source ← instantiateMVars (← elabTermAndSynthesize source none)
  let width ← instantiateMVars (← elabTermAndSynthesize width (some (mkConst ``Nat)))
  let count ← instantiateMVars (← elabTermAndSynthesize count (some (mkConst ``Nat)))
  let expression ← mkAppM ``recoveryWidthBudget #[source, width, count]
  let definitions := #[recoveryDefinitions, decodingDefinitions, arithmeticDefinitions]
  let rules : SimpTheorems ← definitions.foldlM
    (fun state names => names.foldlM (fun inner name => inner.addDeclToUnfold name) state) {}
  let rules ← recoveryRewrites.foldlM (fun state name => state.addConst name) rules
  let context ← Simp.mkContext (config := {}) (simpTheorems := #[rules])
  let (result, _) ← Meta.simp expression context
  match kind.getId with
  | `events => pure result.expr
  | `equality => result.getProof' expression
  | _ => throwError "Unknown all-order DLP recovery field"

end

end QuantumAlg.FiniteCyclicDLP.OrderEndpoint
