/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.SpanTwo.Select

/-! # Recover the selected literal arm from every syntactic path -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.ActivePrefixTree

open Execution

noncomputable section

variable {width : Nat} {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
  (flags : Fin width → CInputRef ctx .bit)
  (arm : List (Fin width) → UnitaryCircuit gates oracles ctx.quantumLayout)

/-- Each syntactic path determines the single stored unitary at its selected leaf. -/
def pathLabel : (tree : ActivePrefixTree width) →
    (tree.code (operations := operations) (services := services) flags arm).Path → List (Fin width)
  | .leaf active, _ => active
  | .test _ yes no, path => by
    let yesCode := yes.code (operations := operations) (services := services) flags arm
    let noCode := no.code (operations := operations) (services := services) flags arm
    change Sum yesCode.Path noCode.Path at path
    exact path.elim (pathLabel yes) (pathLabel no)

/-- Interpret a typed child selection as the actual parent circuit's decision path. -/
def testPath (index : Fin width) (yes no : ActivePrefixTree width)
    (child : Sum (yes.code (operations := operations) (services := services) flags arm).Path
      (no.code (operations := operations) (services := services) flags arm).Path) :
    ((ActivePrefixTree.test index yes no).code
      (operations := operations) (services := services) flags arm).Path := by
  change Sum (yes.code (operations := operations) (services := services) flags arm).Path
    (no.code (operations := operations) (services := services) flags arm).Path
  exact child

lemma testPath_label (index : Fin width) (yes no : ActivePrefixTree width)
    (child : Sum (yes.code (operations := operations) (services := services) flags arm).Path
      (no.code (operations := operations) (services := services) flags arm).Path) :
    (ActivePrefixTree.test index yes no).pathLabel flags arm
      (testPath flags arm index yes no child) =
      child.elim (yes.pathLabel flags arm) (no.pathLabel flags arm) := by
  cases child <;> rfl

lemma eventTrace_pathLabel (tree : ActivePrefixTree width)
    (path : (tree.code (operations := operations) (services := services) flags arm).Path) :
    (tree.code flags arm).eventTrace path =
      (arm (tree.pathLabel flags arm path)).eventTrace operations services := by
  induction tree with
  | leaf active =>
    cases path
    rfl
  | test _ _ _ ihYes ihNo =>
    cases path with
    | inl child => exact ihYes child
    | inr child => exact ihNo child

lemma eventDepth_pathLabel (tree : ActivePrefixTree width)
    (path : (tree.code (operations := operations) (services := services) flags arm).Path) :
    (tree.code flags arm).eventDepth path =
      (arm (tree.pathLabel flags arm path)).eventDepth operations services := by
  induction tree with
  | leaf active =>
    cases path
    rfl
  | test _ _ _ ihYes ihNo =>
    cases path with
    | inl child => exact ihYes child
    | inr child => exact ihNo child

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.ActivePrefixTree
