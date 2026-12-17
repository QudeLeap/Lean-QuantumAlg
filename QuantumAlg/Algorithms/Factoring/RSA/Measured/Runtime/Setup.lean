/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Frame.Separation
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Parameters
import all QuantumAlg.Core.Execution.State.Support
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Prepared

/-! # Actual source and paid setup establish the next member's input domain -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured

private lemma unit_cast_value {original actual : Nat} (same : actual = original)
    (unit : (ZMod original)ˣ) :
    ((cast (congrArg (fun value : Nat => (ZMod value)ˣ) same.symm) unit : (ZMod actual)ˣ) :
        ZMod actual).val =
      (unit : ZMod original).val := by
  subst actual
  rfl

variable {batchExtra : Nat} [configuration : Configuration batchExtra]

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N count : Nat) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
  (batch : Fin count)

private abbrev batchParameter :=
  FirstAccepted.cellRead (parameterRef base N count batch)

private abbrev liveParameter :=
  FirstAccepted.cellRead (bankWrite noQuantum N count (parameterRef base N count batch))

private abbrev liveModulus := bankInput noQuantum N count (frameModulus N count modulus)

private abbrev setupCallerView :=
  parentStore (callerContext base N count) (caller_noQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)

/-- The real original sampled parameter selects the legal values of the stored member inputs. -/
def batchInputDomain (store : Store (callerContext base N count)) : Prop :=
  let cells := frameCells base N count
  let param := store.read (batchParameter base N count batch)
  ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.CallerInput
    (callerContext base N count) (arithmeticBits N) (FirstAccepted.cellRead cells.generator)
    (FirstAccepted.cellRead cells.target) (frameModulus N count modulus) (modulusWord N)
    (parameterGenerator N param) (parameterTargetWord N param) store

private lemma parent_input_read {shape : CShape}
    (store : Store (bankContext base noQuantum N count))
    (ref : CInputRef (callerContext base N count) shape) :
    (setupCallerView base noQuantum N count store).read ref =
      store.read (bankInput noQuantum N count ref) :=
  ((parentTransport (callerContext base N count) (caller_noQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)).workspaceTransport_restrict_readsAs
    store ref).symm

/-- Actual setup preserves the drawn parameter and gives the original units for the live member. -/
lemma setup_store_domain (input : Input N) (before : Store (bankContext base noQuantum N count))
    (modulusValue : (before.read (liveModulus base noQuantum N count modulus)).toNat = N)
    (choice : Fin (2 ^ residueSamplingBits N))
    (stored : before.read (liveParameter base noQuantum N count batch) =
      parameterValue input choice) :
    let after := (Trial.setupStep (liveModulus base noQuantum N count modulus)
      (liveParameter base noQuantum N count batch) (bankCells base noQuantum N count) before).1
    batchInputDomain base N count modulus batch (setupCallerView base noQuantum N count after) :=
  by
    dsimp only
    let modulusRead := liveModulus base noQuantum N count modulus
    let parameterRead := liveParameter base noQuantum N count batch
    let cells := bankCells base noQuantum N count
    let after := (Trial.setupStep modulusRead parameterRead cells before).1
    let callerStore := setupCallerView base noQuantum N count after
    have separated := bank_setup_separation base N count noQuantum modulus
    have computed := Trial.setup_values_of_sample modulusRead parameterRead cells input
      separated.1 separated.2 before modulusValue choice stored
    have sameParam : callerStore.read (batchParameter base N count batch) =
        before.read parameterRead :=
      (parent_input_read base noQuantum N count after (batchParameter base N count batch)).trans
        (Trial.setup_read_other modulusRead parameterRead cells before parameterRead
          (bank_parameter_avoids_setup base N count noQuantum batch))
    have generatorRead := parent_input_read base noQuantum N count after
      (FirstAccepted.cellRead (frameCells base N count).generator)
    have targetRead := parent_input_read base noQuantum N count after
      (FirstAccepted.cellRead (frameCells base N count).target)
    have modulusAtParent := parent_input_read base noQuantum N count after
      (frameModulus N count modulus)
    change batchInputDomain base N count modulus batch callerStore
    unfold batchInputDomain ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.CallerInput
    refine ⟨(congrArg CShape.Value.toNat modulusAtParent).trans
      (computed.1.trans (measuredRSA_modulusWord_toNat N).symm), ?_, ?_⟩
    · rw [sameParam]
      exact (congrArg CShape.Value.toNat generatorRead).trans
        (computed.2.1.trans (unit_cast_value (measuredRSA_modulusWord_toNat N) _).symm)
    · rw [sameParam]
      exact (congrArg CShape.Value.toNat targetRead).trans
        (computed.2.2.trans (unit_cast_value (measuredRSA_modulusWord_toNat N) _).symm)

/-- Every positive record of the actual setup has the original member input domain. -/
lemma setupBatch_supported (input : Input N) (environment : Model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (bankContext base noQuantum N count) Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (liveModulus base noQuantum N count modulus)).toNat = N ∧
        ∃ choice : Fin (2 ^ residueSamplingBits N),
          entry.1.read (liveParameter base noQuantum N count batch) =
            parameterValue input choice) :
    let ready := (setupBatch base noQuantum N modulus count batch).execute
      environment Reference state
    ∀ entry, 0 < (ready.block entry).mass → batchInputDomain base N count modulus batch
      (setupCallerView base noQuantum N count entry.1) := by
  classical
  dsimp only
  intro entry positive
  let source := liveModulus base noQuantum N count modulus
  let parameter := liveParameter base noQuantum N count batch
  let cells := bankCells base noQuantum N count
  change 0 < (((Trial.setup source parameter cells).execute environment Reference state).block
    entry).mass at positive
  rw [Trial.setup_execute source parameter cells environment Reference state] at positive
  obtain ⟨original, same, oldPositive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff _ _ _).mp positive
  obtain ⟨modulusValue, choice, stored⟩ := admitted original oldPositive
  have readback : (Trial.setupStep (liveModulus base noQuantum N count modulus)
      (liveParameter base noQuantum N count batch) (bankCells base noQuantum N count)
      original.1).1 = entry.1 := congrArg Prod.fst same
  rw [← readback]
  exact setup_store_domain base noQuantum N count modulus batch input original.1
    modulusValue choice stored

/-- A later actual source draw and setup establish the next member's domain in the live bank. -/
lemma next_source_setup_supported (input : Input N) (environment : Model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (bankContext base noQuantum N count) Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (liveModulus base noQuantum N count modulus)).toNat = N) :
    let next := ((nextSource base noQuantum N modulus count batch).seq
      (setupBatch base noQuantum N modulus count batch)).execute environment Reference state
    ∀ entry, 0 < (next.block entry).mass → batchInputDomain base N count modulus batch
      (setupCallerView base noQuantum N count entry.1) := by
  let draw := nextSource base noQuantum N modulus count batch
  let setup := setupBatch base noQuantum N modulus count batch
  let drawn := draw.execute environment Reference state
  have separation := bank_source_writable base N count noQuantum modulus batch
  have source := Source.draw_supported N (liveModulus base noQuantum N count modulus)
    (bankWrite noQuantum N count (parameterRef base N count batch)) input
    (bankWrite noQuantum N count (sampleRef base N count batch)) separation.1 separation.2
    environment Reference state admitted
  have ready := setupBatch_supported base noQuantum N count modulus batch input
    environment Reference drawn source
  dsimp only
  intro entry positive
  rw [Circuit.execute_seq] at positive
  exact State.supported_store_mapHistory (setup.execute environment Reference drawn) _
    (fun store => batchInputDomain base N count modulus batch
      (setupCallerView base noQuantum N count store)) ready entry positive

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
