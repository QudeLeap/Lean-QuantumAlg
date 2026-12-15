/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Prepared

/-!
# Exact full CQ execution of the once-prepared, twice-used runtime bank

The actual preparation tensors the fresh physical prefix with the entire
old state and reference. The same real scratch scope then loads the original
stored modulus, performs both original native lists, unloads and pops its
classical bit. Every historical path and arbitrary persistent service state
is retained. No normalization or factorization of the old state is imposed.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank.Prepared

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec BinaryLabelEncoding

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable (w : Nat) {ctx : RuntimeCtx .quantum}
  (key : StorageKey) (fresh : key ∉ ctx.keys)
  (disjoint : List.Disjoint (layout w).identities ctx.physicalIdx)
  {services : ClassicalOracleModel}
  (sameWires : (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wires =
    (post w key fresh disjoint).quantumLayout.wires)
  (input : CInputRef ctx (.unsignedWord (w + 1))) (ports : RuntimeCoordinates.Ports)

/-- The interpreter's actual physical zero preparation, retaining the complete input history. -/
def preparedState {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    State (post w key fresh disjoint) Reference (services.HiddenState ×
      (History × (prepare (services := services) w key fresh disjoint).Path)) :=
  (state.prepare key (layout w) fresh disjoint (BasisPreparation.zero _)).mapHistory
    (fun record => (record.1.1, (record.1.2, record.2)))

lemma prepare_execute (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (prepare w key fresh disjoint).execute environment Reference state =
      preparedState w key fresh disjoint state :=
  Circuit.execute_prepareZero environment state key (layout w) fresh disjoint

/-- The correlated target uses the original source-word operator and real loader records. -/
def scopeTargetState {Reference : Register} {History : Type} [Fintype History]
    (environment : (StoredWordInput.model services).Environment)
    (state : State (post w key fresh disjoint) Reference (services.HiddenState × History)) :
    State (post w key fresh disjoint) Reference (services.HiddenState ×
      (History × (scope (services := services) w key fresh disjoint sameWires input ports).Path)) :=
  State.popWorkspace (post w key fresh disjoint).canonicalFreshKey .bit
    (post w key fresh disjoint).canonicalFreshKey_fresh
    (((state.pushWorkspace (post w key fresh disjoint).canonicalFreshKey .bit
      (post w key fresh disjoint).canonicalFreshKey_fresh).applyUnitary fun entry =>
        UnitaryOperator.prodTensor
          (StoredWordScope.operator (QubitLayout.canonical (prefixEncoding w).width) sameWires
            (modulusWord w) (source w key fresh disjoint input)
            (post w key fresh disjoint).canonicalFreshKey
            (post w key fresh disjoint).canonicalFreshKey_fresh (twoGates w ports)
            entry.1 environment.quantum) (1 : UnitaryOperator Reference)).mapClassical
              (fun entry =>
                let result := StoredWordScope.bodyRecord
                  (QubitLayout.canonical (prefixEncoding w).width) sameWires (modulusWord w)
                  (source w key fresh disjoint input) (post w key fresh disjoint).canonicalFreshKey
                  (post w key fresh disjoint).canonicalFreshKey_fresh (twoGates w ports) entry.1
                (result.1, (entry.2.1, (entry.2.2, result.2)))))

/-- The concrete two-forward-native body has exactly the full CQ target of the paid scope. -/
lemma scope_execute (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (post w key fresh disjoint) Reference (services.HiddenState × History)) :
    (scope w key fresh disjoint sameWires input ports).execute environment Reference state =
      scopeTargetState w key fresh disjoint sameWires input ports environment state :=
  StoredWordScope.code_execute _ sameWires (modulusWord w) (source w key fresh disjoint input)
    _ _ (twoGates w ports) environment Reference state

/-- One actual full-bank allocation encloses this same scratch and both forward native calls. -/
lemma code_execute (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (code w key fresh disjoint sameWires input ports).execute environment Reference state =
      (scopeTargetState w key fresh disjoint sameWires input ports environment
        (preparedState w key fresh disjoint state)).mapHistory (fun history =>
          (history.1, (history.2.1.1, (history.2.1.2, history.2.2)))) := by
  change ((scope w key fresh disjoint sameWires input ports).execute environment Reference
    ((prepare w key fresh disjoint).execute environment Reference state)).mapHistory
      (fun history => (history.1, (history.2.1.1, (history.2.1.2, history.2.2)))) = _
  rw [prepare_execute, scope_execute]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Actual quantum allocation preserves the original numeric modulus in its existing Store cell. -/
lemma prepared_source_word (store : Store ctx) :
    StoredWordInput.storedWord (source w key fresh disjoint input)
      (store.pushOwnedLayout key (layout w) fresh disjoint) =
        StoredWordInput.storedWord input store := by
  apply Fin.ext
  change ((store.pushOwnedLayout key (layout w) fresh disjoint).read
    (source w key fresh disjoint input)).toNat = _
  rw [source_read]
  rfl

/-- Both loaded X schedules read exactly the input from before either allocation. -/
lemma scoped_source_word (store : Store ctx) :
    StoredWordInput.storedWord
      (StoredWordScope.source (source w key fresh disjoint input)
        (post w key fresh disjoint).canonicalFreshKey
        (post w key fresh disjoint).canonicalFreshKey_fresh)
      ((store.pushOwnedLayout key (layout w) fresh disjoint).pushWorkspace
        (post w key fresh disjoint).canonicalFreshKey .bit
        (post w key fresh disjoint).canonicalFreshKey_fresh) =
      StoredWordInput.storedWord input store := by
  rw [StoredWordScope.entered_word, prepared_source_word]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank.Prepared
