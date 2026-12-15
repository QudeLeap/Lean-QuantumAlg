/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.Transport
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit.Observation
import Lean.Elab.Tactic.Omega

/-! # Actual stored-leaf execution and the original native selector have equal matrices -/

namespace QuantumAlg.EncodedBit.WindowLookup.SelectorFrame

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel}

/-- A protected Store observation fixes the entire original selector product. -/
lemma circuitAtOperator_eq_native {Value : Type} (frame : SelectorFrame encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (callback : Fin (2 ^ width) →
      Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false)
    (record : ∀ label, Store ctx → Store ctx × (callback label).Path)
    (operator : Fin (2 ^ width) → Store ctx → UnitaryOperator ctx.register)
    (observe : Store ctx → Value)
    (preserved : ∀ label store, observe (record label store).1 = observe store)
    (native : Fin (2 ^ width) → Value →
      UnitaryCircuit AlgorithmGate.model oracles physical.toQuantum)
    (environment : oracles.Interpretation)
    (agrees : ∀ label store, operator label store =
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (native label (observe store))).matrix environment)
    {remaining : Nat} (tree : SelectorTrie remaining) (depth : Nat)
    (fits : depth + remaining = width) (offset : Nat)
    (bounded : offset + 2 ^ remaining ≤ 2 ^ width) (store : Store ctx) :
    frame.circuitAtOperator physical sameWires callback record operator environment
        tree depth fits offset bounded store =
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (frame.programAt physical oracles (fun label => native label (observe store))
          tree depth fits offset bounded)).matrix environment := by
  induction tree generalizing depth offset store with
  | skip remaining =>
      simp only [circuitAtOperator, programAt, unitaryOfEqualWires_matrix,
        UnitaryCircuit.identity_matrix, UnitaryOperator.unitaryOperator_reindex_one]
  | leaf =>
      unfold circuitAtOperator programAt
      exact agrees _ store
  | @fork remaining left right leftIH rightIH =>
      let afterLeft := (frame.circuitAtRecord physical sameWires callback record
        left (depth + 1) (by omega) offset (left_bound bounded) store).1
      have kept : observe afterLeft = observe store :=
        frame.circuitAtRecord_observe physical sameWires callback record observe preserved
          left (depth + 1) (by omega) offset (left_bound bounded) store
      have leftMatrix := leftIH (depth + 1) (by omega) offset (left_bound bounded) store
      have rightMatrix := rightIH (depth + 1) (by omega) (offset + 2 ^ remaining)
        (right_bound bounded) afterLeft
      rw [kept] at rightMatrix
      simp only [circuitAtOperator, programAt, RuntimeTable.MaskControlled.equalWires_seq_matrix]
      rw [leftMatrix, rightMatrix]

end

end QuantumAlg.EncodedBit.WindowLookup.SelectorFrame
