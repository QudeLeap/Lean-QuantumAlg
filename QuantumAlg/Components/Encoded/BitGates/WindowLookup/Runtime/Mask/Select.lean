/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Bit
import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Execution.Time

/-! # First active position of an already separated physical mask interval -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskSelection

noncomputable section

open Execution

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum} {count : Nat}

private abbrev Model (gates : GateModel) (oracles : OracleModel)
    (operations : ClassicalOpModel) (services : ClassicalOracleModel) :=
  ExecutionModel.quantum gates oracles operations services

private abbrev Body (gates : GateModel) (oracles : OracleModel)
    (operations : ClassicalOpModel) (services : ClassicalOracleModel) (ctx : RuntimeCtx .quantum) :=
  Circuit (Model gates oracles operations services) ctx ctx false

variable (flags : Fin count → CInputRef ctx .bit)
  (chosen : Fin count → Body gates oracles operations services ctx)
  (empty : Body gates oracles operations services ctx)

/-- Each runtime read selects one of two fixed children; every gate position is static. -/
def code : List (Fin count) → Body gates oracles operations services ctx
  | [] => empty
  | index :: later => .ifBit (flags index) (chosen index) (code later)

variable (chosenRecord : ∀ index, Store ctx → Store ctx × (chosen index).Path)
  (emptyRecord : Store ctx → Store ctx × empty.Path)

/-- The actual branch path and the selected child's Store update. -/
def record : (positions : List (Fin count)) → Store ctx →
    Store ctx × (code flags chosen empty positions).Path
  | [], store => emptyRecord store
  | index :: later, store => by
      let remaining : Body gates oracles operations services ctx := code flags chosen empty later
      change Store ctx × (Circuit.ifBit (flags index) (chosen index) remaining).Path
      exact Circuit.ifBitStoreRecord (flags index) (chosen index) remaining
        (chosenRecord index) (record later) store

/-- When the fixed children have no Store writes, the selected Store is exactly the original. -/
lemma record_store (chosenKept : ∀ index store, (chosenRecord index store).1 = store)
    (emptyKept : ∀ store, (emptyRecord store).1 = store) (positions : List (Fin count))
    (store : Store ctx) :
    (record flags chosen empty chosenRecord emptyRecord positions store).1 = store := by
  induction positions with
  | nil => exact emptyKept store
  | cons index later ih =>
      change (Circuit.ifBitStoreRecord (flags index) (chosen index) (code flags chosen empty later)
        (chosenRecord index) (record flags chosen empty chosenRecord emptyRecord later) store).1 = _
      rw [Circuit.ifBitStoreRecord_store, chosenKept, ih, ite_self]

variable (chosenOperator : Fin count → Store ctx → UnitaryOperator ctx.register)
  (emptyOperator : Store ctx → UnitaryOperator ctx.register)

/-- Interpret only the already stored arms on the incoming complete Store. -/
def operator (store : Store ctx) : List (Fin count) → UnitaryOperator ctx.register
  | [] => emptyOperator store
  | index :: later =>
      if (store.read (flags index)).toBool then chosenOperator index store else operator store later

/-- The actual selected child retains every Store/History/Reference block. -/
lemma execute_record (environment : (Model gates oracles operations services).Environment)
    (chosenLaw : ∀ index (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
        Circuit.ExecutesStoreUnitaryRecord (chosen index) (chosenRecord index)
          (chosenOperator index) environment Reference state)
    (emptyLaw : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
        Circuit.ExecutesStoreUnitaryRecord empty emptyRecord emptyOperator
          environment Reference state)
    (positions : List (Fin count)) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (code flags chosen empty positions)
      (record flags chosen empty chosenRecord emptyRecord positions)
      (fun store => operator flags chosenOperator emptyOperator store positions)
      environment Reference state := by
  induction positions generalizing Reference History with
  | nil => exact emptyLaw Reference state
  | cons index later ih =>
      exact Circuit.execute_ifBitStoreUnitaryRecord (chosen index)
        (code flags chosen empty later) (flags index) (chosenRecord index)
        (record flags chosen empty chosenRecord emptyRecord later) (chosenOperator index)
        (fun store => operator flags chosenOperator emptyOperator store later) environment
        (chosenLaw index) (fun reference {_} _ child => ih reference child) Reference state

/-- One stored selection takes at most the maximum native time of its actual arms. -/
lemma quantumTime_le (positions : List (Fin count)) (limit : Nat)
    (chosenBound : ∀ index path, (chosen index).quantumTime path ≤ limit)
    (emptyBound : ∀ path, empty.quantumTime path ≤ limit)
    (path : (code flags chosen empty positions).Path) :
    (code flags chosen empty positions).quantumTime path ≤ limit := by
  induction positions with
  | nil => exact emptyBound path
  | cons index later ih =>
      cases path with
      | inl selected => exact chosenBound index selected
      | inr laterPath => exact ih laterPath

/-- Static size counts both stored subtrees at every dispatch. -/
lemma size_eq (positions : List (Fin count)) :
    (code flags chosen empty positions).size = empty.size +
      (positions.map fun index => 1 + (chosen index).size).sum := by
  induction positions with
  | nil => rfl
  | cons index later ih =>
      change 1 + (chosen index).size + (code flags chosen empty later).size =
        empty.size + (1 + (chosen index).size + (later.map fun next => 1 + (chosen next).size).sum)
      rw [ih]
      ac_rfl

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskSelection
