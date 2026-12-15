/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared.Point
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Complete
import all QuantumAlg.Core.Execution.Reference.ClassicalTag.Operations
import all QuantumAlg.Core.Execution.Instrument.Sequence.Blocks

/-!
# Complete common Point blocks on their actual bijective histories

The full literal matrix family is read at the inverse of the true common
history coordinate. All original sectors and the complete reference remain.
The one-time Seed and digit Hadamards are composed at their actual output;
this block law does not assert their numerical support or a resource bound.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData
noncomputable section
open Execution

private lemma blocks_of_history_equiv
    {ctx : RuntimeCtx .quantum} {Reference : Register}
    {OldHistory NewHistory : Type} [Fintype OldHistory] [Fintype NewHistory]
    (before : State ctx Reference OldHistory) (after : State ctx Reference NewHistory)
    (back : NewHistory ≃ OldHistory) (same : before = after.mapHistory back) :
    (fun returned => (after.block returned).matrix) =
      (fun returned => (before.block (returned.1, back returned.2)).matrix) := by
  funext returned
  apply Matrix.ext
  intro row column
  have observed := congrArg
    (fun output : State ctx Reference OldHistory =>
      (output.block (returned.1, back returned.2)).matrix row column) same
  have remapped := State.mapHistory_equiv_entry after back
    returned.1 (back returned.2) row column
  simpa only [Equiv.symm_apply_apply] using (observed.trans remapped).symm

/-- Every hidden, previous and new-path coordinate is retained by this inverse bijection. -/
private def historyBack {Hidden History OldPath NewPath : Type}
    (paths : OldPath ≃ NewPath) :
    (Hidden × (History × NewPath)) ≃ (Hidden × (History × OldPath)) :=
  (Equiv.refl Hidden).prodCongr ((Equiv.refl History).prodCongr paths.symm)

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel}

/-- The original full-sector Point matrix family at the exact inverse common record. -/
def commonPointBlocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (Store ctx × (services.HiddenState ×
      (History × (data.commonGroupedPoint (services := services)).Path))) →
      HilbertOperator (ctx.register.prod Reference) :=
  fun returned => data.completePointBlocks environment Reference state
    (returned.1, historyBack (Hidden := services.HiddenState) (History := History)
      (data.commonPointPaths (services := services)) returned.2)

/-- The actual common Point retains every complete original block through its true history. -/
lemma common_point_code_blocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (fun returned =>
      (((data.commonGroupedPoint (services := services)).execute
        environment Reference state).block returned).matrix) =
      data.commonPointBlocks environment Reference state := by
  have moved := blocks_of_history_equiv
    ((data.completePointCode (services := services)).execute environment Reference state)
    ((data.commonGroupedPoint (services := services)).execute environment Reference state)
    (historyBack (Hidden := services.HiddenState) (History := History)
      (data.commonPointPaths (services := services)))
    (data.literal_point_common_execute environment Reference state)
  refine moved.trans ?_
  funext returned
  exact congrFun (data.complete_point_code_blocks environment Reference state)
    (returned.1, historyBack (Hidden := services.HiddenState) (History := History)
      (data.commonPointPaths (services := services)) returned.2)

/-- The unique original Seed and digit Hadamards feed the same literal full-sector Point. -/
private def seededLiteralPointBlocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (Store ctx × (services.HiddenState ×
      (History × (data.originalSeededPointCode (services := services)).Path))) →
      HilbertOperator (ctx.register.prod Reference) :=
  Instrument.sequenceBlocks (data.sharedChainSeedCode (services := services))
    (data.completePointCode (services := services)) Reference
    (data.completePointBlocks environment Reference
      ((data.sharedChainSeedCode (services := services)).execute environment Reference state))

private lemma seeded_literal_point_code_blocks
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (fun returned =>
      (((data.originalSeededPointCode (services := services)).execute
        environment Reference state).block returned).matrix) =
      data.seededLiteralPointBlocks environment Reference state := by
  have last := data.complete_point_code_blocks environment Reference
    ((data.sharedChainSeedCode (services := services)).execute environment Reference state)
  let combine := @Instrument.sequenceBlocks_actual (Call.Control.model services) ctx false
    (data.sharedChainSeedCode (services := services))
    (data.completePointCode (services := services)) environment Reference History historyFinite
    state ((data.sharedChainSeedCode (services := services)).execute environment Reference state)
  let withFirst := combine rfl
  let withBlocks := withFirst (data.completePointBlocks environment Reference
    ((data.sharedChainSeedCode (services := services)).execute environment Reference state))
  exact withBlocks last

/-- The actual common Chain uses the full literal family after its one original Seed/H section. -/
def commonChainBlocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (Store ctx × (services.HiddenState ×
      (History × (data.commonChainCode (services := services)).Path))) →
      HilbertOperator (ctx.register.prod Reference) :=
  fun returned => data.seededLiteralPointBlocks environment Reference state
    (returned.1, historyBack (Hidden := services.HiddenState) (History := History)
      (data.seededPointPaths (services := services)) returned.2)

/-- Every original sector, measured path, native Unit coordinate and full Reference survives. -/
lemma common_chain_code_blocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (fun returned =>
      (((data.commonChainCode (services := services)).execute
        environment Reference state).block returned).matrix) =
      data.commonChainBlocks environment Reference state := by
  have moved := blocks_of_history_equiv
    ((data.originalSeededPointCode (services := services)).execute environment Reference state)
    ((data.commonChainCode (services := services)).execute environment Reference state)
    (historyBack (Hidden := services.HiddenState) (History := History)
      (data.seededPointPaths (services := services)))
    (data.seeded_point_common_execute environment Reference state)
  refine moved.trans ?_
  funext returned
  exact congrFun (data.seeded_literal_point_code_blocks environment Reference state)
    (returned.1, historyBack (Hidden := services.HiddenState) (History := History)
      (data.seededPointPaths (services := services)) returned.2)

end
end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
