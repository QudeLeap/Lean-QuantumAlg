/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.SpanTwo.Select
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Path.Decode

/-! # Read back the actual selected child path before decoding it -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.ActivePrefixTree

open Execution

noncomputable section

variable {width : Nat} {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
  (flags : Fin width → CInputRef ctx .bit)
  (arm : List (Fin width) → UnitaryCircuit gates oracles ctx.quantumLayout)

/-- The actual returned path is the selected true-child path. -/
lemma record_path_left (index : Fin width) (yes no : ActivePrefixTree width) (store : Store ctx)
    (enabled : (store.read (flags index)).toBool = true) :
    ((ActivePrefixTree.test index yes no).record
      (operations := operations) (services := services) flags arm store).2 =
      testPath flags arm index yes no (Sum.inl (yes.record flags arm store).2) := by
  let yesCode := yes.code (operations := operations) (services := services) flags arm
  let noCode := no.code (operations := operations) (services := services) flags arm
  change (Circuit.ifBitStoreRecord (flags index) yesCode noCode
    (yes.record flags arm) (no.record flags arm) store).2 = _
  rw [Circuit.ifBitStoreRecord, ite_eq_left enabled]
  rfl

/-- The actual returned path is the selected false-child path. -/
lemma record_path_right (index : Fin width) (yes no : ActivePrefixTree width) (store : Store ctx)
    (disabled : ¬ (store.read (flags index)).toBool = true) :
    ((ActivePrefixTree.test index yes no).record
      (operations := operations) (services := services) flags arm store).2 =
      testPath flags arm index yes no (Sum.inr (no.record flags arm store).2) := by
  let yesCode := yes.code (operations := operations) (services := services) flags arm
  let noCode := no.code (operations := operations) (services := services) flags arm
  change (Circuit.ifBitStoreRecord (flags index) yesCode noCode
    (yes.record flags arm) (no.record flags arm) store).2 = _
  rw [Circuit.ifBitStoreRecord, ite_eq_right disabled]
  rfl


end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.ActivePrefixTree
