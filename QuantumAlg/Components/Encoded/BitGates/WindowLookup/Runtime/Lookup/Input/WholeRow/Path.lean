/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.SpanTwo.Select
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Path.Decode
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Path.Readback

/-! # Recover the selected literal arm from every syntactic path -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.ActivePrefixTree

open Execution

noncomputable section

variable {width : Nat} {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
  (flags : Fin width → CInputRef ctx .bit)
  (arm : List (Fin width) → UnitaryCircuit gates oracles ctx.quantumLayout)

lemma pathLabel_record (tree : ActivePrefixTree width) (store : Store ctx) :
    tree.pathLabel (operations := operations) (services := services) flags arm
      (tree.record flags arm store).2 =
      tree.selected (fun i => (store.read (flags i)).toBool) := by
  induction tree with
  | leaf => rfl
  | test index yes no ihYes ihNo =>
    by_cases enabled : (store.read (flags index)).toBool = true
    · simpa only [record_path_left flags arm index yes no store enabled, testPath_label,
        Sum.elim_inl, selected, ite_eq_left enabled] using ihYes
    · simpa only [record_path_right flags arm index yes no store enabled, testPath_label,
        Sum.elim_inr, selected, ite_eq_right enabled] using ihNo


end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.ActivePrefixTree
