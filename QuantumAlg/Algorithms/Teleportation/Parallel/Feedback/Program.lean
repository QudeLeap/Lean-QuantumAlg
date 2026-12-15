/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.View
import all QuantumAlg.Components.Gates.ClassicalMask.Native.Execution
import all QuantumAlg.Core.Execution.Circuit.LayoutView
import all QuantumAlg.Core.Execution.Circuit.Allocation

/-!
# Two actual parallel feedback banks on the original supplied systems

The X bank reads Alice's second result in every block. The following Z bank
reads Alice's first result. Both use the same physical block partition and
Bob positions; X precedes Z on each Bob. Each bank is genuinely parallel
across blocks. The scope uses the one existing circuit interpreter and keeps
the complete input frame and every original measured result cell live.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel.Feedback

open Execution Gate.ClassicalMask

noncomputable section

private lemma partitionTree_size (count : Nat) (selected : List (Fin count))
    (keys : ((entries count selected).map RuntimeEntry.key).Nodup)
    (physical : (((entries count selected).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup) (side : Fin 2)
    (operator : UnitaryOperator (Qubits 1)) (oracles : OracleModel)
    (operations : ClassicalOpModel) :
    ∀ services, ((partitionTree count selected keys physical side).nativeCode
      operator oracles operations services).size = 6 * selected.length + 1 := by
  induction selected with
  | nil => intro services; rfl
  | cons block selected ih =>
      intro services
      simp only [partitionTree, Tree.nativeCode, Circuit.size, Block.tree,
        Selector.native_size, ih, List.length_cons]
      omega

private lemma tree_size (count : Nat) (side : Fin 2)
    (operator : UnitaryOperator (Qubits 1)) (oracles : OracleModel)
    (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    ((tree count side).nativeCode operator oracles operations services).size = 6 * count + 1 := by
  exact (partitionTree_size count (blocks count)
    (keys_nodup count _ (blocks_nodup count))
    (physical_nodup count _ (blocks_nodup count))
    side operator oracles operations services).trans
    (congrArg (fun length : Nat => 6 * length + 1)
      (show (blocks count).length = count from List.length_ofFn))

variable (count : Nat) (oracles : OracleModel) (operations : ClassicalOpModel)
  (services : ClassicalOracleModel)

/-- Two source-fixed native banks, in the original X-then-Z correction order. -/
def body : Circuit (.quantum AlgorithmGate.model oracles operations services)
    (context count) (context count) false :=
  .seq ((tree count 1).nativeCode Gate.XOp oracles operations services)
    ((tree count 0).nativeCode Gate.ZOp oracles operations services)

/-- The complete supplied frame is grouped once around both allocation-free banks. -/
def code : Circuit (.quantum AlgorithmGate.model oracles operations services)
    (Parallel.context count) (Parallel.context count) false :=
  .quantumLayoutView (view count) (body count oracles operations services)

/-- Both full stored banks, both arms and the one grouping scope have a linear static size. -/
lemma code_size : (code count oracles operations services).size = 12 * count + 4 := by
  change 1 + (1 + ((tree count 1).nativeCode Gate.XOp oracles operations services).size +
    ((tree count 0).nativeCode Gate.ZOp oracles operations services).size) = 12 * count + 4
  rw [tree_size, tree_size]
  omega

/-- Count the native gates actually selected by the two genuine full tree paths. -/
def selectedCount (path : (code count oracles operations services).Path) : Nat :=
  (tree count 1).nativeCount Gate.XOp oracles operations services path.1 +
    (tree count 0).nativeCount Gate.ZOp oracles operations services path.2

lemma selectedCount_le (path : (code count oracles operations services).Path) :
    selectedCount count oracles operations services path ≤ 2 * count := by
  have first := nativeCount_le count 1 Gate.XOp oracles operations services path.1
  have second := nativeCount_le count 0 Gate.ZOp oracles operations services path.2
  change _ + _ ≤ 2 * count
  omega

/-- The complete actual trace consists only of the selected original X and Z native events. -/
lemma code_eventTrace (path : (code count oracles operations services).Path) :
    (code count oracles operations services).eventTrace path =
      List.replicate (selectedCount count oracles operations services path)
        (Resource.Event.gate
          (model := .quantum AlgorithmGate.model oracles operations services) .singleQubit) := by
  change ((tree count 1).nativeCode Gate.XOp oracles operations services).eventTrace path.1 ++
      ((tree count 0).nativeCode Gate.ZOp oracles operations services).eventTrace path.2 = _
  rw [Tree.native_eventTrace, Tree.native_eventTrace]
  exact (List.replicate_add _ _ _).symm

/-- The complete correction uses two quantum layers, independently of the number of blocks. -/
lemma code_quantumTime_le (path : (code count oracles operations services).Path) :
    (code count oracles operations services).quantumTime path ≤ 2 := by
  change ((tree count 1).nativeCode Gate.XOp oracles operations services).quantumTime path.1 +
      ((tree count 0).nativeCode Gate.ZOp oracles operations services).quantumTime path.2 ≤ 2
  have first := quantumTime_le count 1 Gate.XOp oracles operations services path.1
  have second := quantumTime_le count 0 Gate.ZOp oracles operations services path.2
  omega

/-- The zero-block case performs no quantum work, including in both empty tree branches. -/
lemma code_zero_quantumTime (path : (code 0 oracles operations services).Path) :
    (code 0 oracles operations services).quantumTime path = 0 := rfl

/-- Both original measured cells and all supplied systems remain resident throughout. -/
lemma code_peakResidentSpace (path : (code count oracles operations services).Path) :
    (code count oracles operations services).peakResidentSpace path =
      (Parallel.context count).residentSpace :=
  (code count oracles operations services).fixed_peakResidentSpace path

/-- No correction bit or quantum system is allocated beyond the original retained cells. -/
lemma code_peakAuxiliarySpace (path : (code count oracles operations services).Path) :
    (code count oracles operations services).peakAuxiliarySpace path =
      (Parallel.context count).auxiliarySpace :=
  (code count oracles operations services).fixed_peakAuxiliarySpace path

/-- The single interpreter runs the same two banks on the exact full scoped state. -/
lemma code_execute
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State (Parallel.context count) Reference (services.HiddenState × History)) :
    (code count oracles operations services).execute environment Reference state =
      (view count).join ((body count oracles operations services).execute environment Reference
        ((view count).split state)) :=
  Circuit.execute_quantumLayoutView (view count) (body count oracles operations services)
    environment Reference state

/-- The complete execution retains its subnormalized mass for every reference and history. -/
lemma code_mass
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State (Parallel.context count) Reference (services.HiddenState × History)) :
    ((code count oracles operations services).execute environment Reference state).mass =
      state.mass :=
  Circuit.execute_mass _ environment Reference state

end

end QuantumAlg.QuantumTeleportation.Parallel.Feedback
