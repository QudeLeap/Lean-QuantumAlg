/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Model.BitWord
import all QuantumAlg.Components.Classical.Oracle.FiniteGroup
import all QuantumAlg.Core.Execution.Circuit.Switch
import all QuantumAlg.Core.Execution.Circuit.Switch.Size
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record

/-! # Original finite-group service queries on the actually borrowed operands -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalFiniteGroupOracle

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]
  {gates : GateModel} {oracles : OracleModel} {ctx : RuntimeCtx .quantum}

local notation "groupModel" => ExecutionModel.quantum gates oracles BitWord.model
  (ClassicalFiniteGroupOracle.model G)

private def groupQuery (query : Query (cardinality G)) (result : CWriteRef ctx .bit) :
    Circuit groupModel ctx ctx :=
  .classicalQuery ⟨query, .storage result.toCStorageRef, result⟩

/-- Each stored arm uses the original service token for exactly one input label. -/
@[implicit_reducible] def groupOperand (operand : CInputRef ctx (.finite (cardinality G)))
    (operation : Fin (cardinality G) → Query (cardinality G))
    (result : CWriteRef ctx .bit) : Circuit groupModel ctx ctx :=
  Circuit.switch operand fun label => groupQuery (operation label) result

/-- Actual candidate bits determine the original square-and-multiply query schedule. -/
def groupPowerStep (generator : CInputRef ctx (.finite (cardinality G)))
    (bit : CInputRef ctx .bit) (result : CWriteRef ctx .bit) : Circuit groupModel ctx ctx :=
  (groupQuery .square result).seq
    (.ifBit (model := groupModel) bit
      (groupOperand (gates := gates) (oracles := oracles) generator Query.multiplyRight result)
      (Circuit.id (model := groupModel) (allowAllocation := true) ctx))

/-- Use the original reset, square, multiply, and equality service grants.
The generator and target are read from the borrowed caller cells. -/
def groupCheck {width : Nat} (generator target : CInputRef ctx (.finite (cardinality G)))
    (candidate : CInputRef ctx (.unsignedWord width))
    (result : CWriteRef ctx .bit) : Circuit groupModel ctx ctx :=
  (groupQuery .reset result).seq
    ((Circuit.forRange width fun index =>
      groupPowerStep generator (.wordBitGet candidate index) result).seq
        (groupOperand target Query.equals result))

/-- The selected service arm contributes just its single original query event. -/
lemma groupOperand_eventTrace (operand : CInputRef ctx (.finite (cardinality G)))
    (operation : Fin (cardinality G) → Query (cardinality G))
    (result : CWriteRef ctx .bit)
    (path : (groupOperand (gates := gates) (oracles := oracles) operand operation result).Path) :
    (groupOperand (gates := gates) (oracles := oracles) operand operation result).eventTrace path =
      [.classicalQuery (queryCoordinate G (operation
        (Circuit.switchPathEquiv operand (fun label =>
          groupQuery (gates := gates) (oracles := oracles) (operation label) result)
        path).1))] := by
  exact Circuit.switch_eventTrace (model := groupModel) (allowAllocation := true) operand
    (fun label => groupQuery (operation label) result) path

lemma groupOperand_path_read (operand : CInputRef ctx (.finite (cardinality G)))
    (operation : Fin (cardinality G) → Query (cardinality G))
    (result : CWriteRef ctx .bit) (environment : (groupModel).Environment)
    (Reference : Register) (value : Fin (cardinality G))
    {History : Type} [Fintype History]
    (state : State ctx Reference ((groupModel).HiddenState × History))
    (fixed : ∀ entry, 0 < (state.block entry).mass → (entry.1.read operand).toFin = value)
    (entry : Store ctx × ((groupModel).HiddenState ×
      (History × (groupOperand (gates := gates) (oracles := oracles) operand operation
        result).Path)))
    (positive : 0 < (((groupOperand (gates := gates) (oracles := oracles) operand operation
      result).execute environment Reference state).block entry).mass) :
    (Circuit.switchPathEquiv operand
      (fun label => groupQuery (gates := gates) (oracles := oracles) (operation label) result)
      entry.2.2.2).1 = value :=
  Circuit.switch_path_selector_of_positive_block (model := groupModel)
    (allowAllocation := true) operand (fun label => groupQuery (operation label) result)
    environment Reference value state fixed entry positive

/-- Count every literal group label and finite comparison in the static allowance. -/
lemma groupOperand_size (operand : CInputRef ctx (.finite (cardinality G)))
    (operation : Fin (cardinality G) → Query (cardinality G))
    (result : CWriteRef ctx .bit) :
    (groupOperand (gates := gates) (oracles := oracles) operand operation result).size ≤
      (cardinality G : Nat) - 1 + cardinality G * 1 :=
  Circuit.switch_size_le (model := groupModel) (allowAllocation := true) operand
    (fun label => groupQuery (operation label) result) 1 (fun _ => le_rfl)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
