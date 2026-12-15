/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Execution.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Columns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Numerical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Returned
import all QuantumAlg.Util.Logic.Ite

/-!
# Actual normal, measured multiplication and native-clear code

Each component equation is constructed from the existing native and full
Call interpreters. The named records and matrices are their chronological
computations on every original Store, service state and finite History.
The circuit retains each native Unit path and the entire owned reset path.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section
open Execution
open scoped BigOperators
attribute [local instance] Classical.decEq
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx) {services : ClassicalOracleModel}

/-- The original typed packed mask and scratch cell are disjoint by their actual shapes. -/
private lemma multiplication_cq_scratch_mask :
    physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys := by
  change physical.scratch.key ∉ [physical.results.mask.key]
  intro occupied
  have same := List.mem_singleton.mp occupied
  have shapes := CStorageRef.storageRef_shape_eq_of_key physical.scratch.toCStorageRef
    physical.results.mask.toCStorageRef same
  cases shapes

/-- Every full original measured multiplication record has the existing actual Kraus product. -/
lemma multiplication_code_blocks
    (environment : (Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (physical.code (services := services) .multiplication).Path))) :
    (((physical.code (services := services) .multiplication).execute environment Reference
      state).block result).matrix =
      ∑ original : Record.StageInput (ctx := ctx) (services := services) History,
        ∑ outcome : ResetOutcome (services := services) physical.frame,
          if returnedRecord (services := services) (History := History) physical
              original outcome = result then
            branch (services := services) (History := History) physical
              environment Reference original outcome * (state.block original).matrix *
              (branch (services := services) (History := History) physical
              environment Reference original outcome).conjTranspose
          else 0 := by
  have actual := Blocks.actual_code_blocks physical (multiplication_cq_scratch_mask physical)
    .multiplication environment Reference state result
  refine actual.trans ?_
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcome _
  exact ite_decisions_irrel _ _ _ _

/-- The original native normal instruction precedes the original complete multiplication Call. -/
def normalPairCode : Circuit (Control.model services) ctx ctx false :=
  (physical.native (services := services) (Chain.Normal.program capacity)).seq
    (physical.code (services := services) .multiplication)

/-- The actual normal path and full multiplication record have the interpreter's association. -/
def normalPairRecord {History : Type}
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (outcome : Unit × ResetOutcome (services := services) physical.frame) :
    Store ctx × (services.HiddenState ×
      (History × (normalPairCode (services := services) physical).Path)) :=
  Chain.Blocks.sequenceRecord (services := services)
    (physical.native (services := services) (Chain.Normal.program capacity))
      (physical.code (services := services) .multiplication)
    (Window.nativeRetainedRecord physical (Chain.Normal.program capacity))
    (returnedRecord (services := services) physical) original outcome

/-- These two real component matrices use the actual returned native Store. -/
def normalPairOperator (environment : (Control.model services).Environment)
    {History : Type} (Reference : Register)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (outcome : Unit × ResetOutcome (services := services) physical.frame) :
    HilbertOperator (ctx.register.prod Reference) :=
  Chain.Blocks.sequenceOperator (services := services) (physical.native (services :=
    services) (Chain.Normal.program capacity))
    (Window.nativeRetainedRecord physical (Chain.Normal.program capacity))
    (Window.nativeRetainedOperator physical (Chain.Normal.program capacity) environment)
    (branch (services := services) physical environment) Reference original outcome

/-- Complete normal and multiplication blocks are proved from their two actual interpreters. -/
lemma normal_pair_code_blocks
    (environment : (Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (normalPairCode (services := services) physical).Path))) :
    (((normalPairCode (services := services) physical).execute environment Reference state).block
      result).matrix =
      ∑ original : Record.StageInput (ctx := ctx) (services := services) History,
        ∑ outcome : Unit × ResetOutcome (services := services) physical.frame,
          if normalPairRecord physical original outcome = result then
            normalPairOperator physical environment Reference original outcome *
              (state.block original).matrix *
              (normalPairOperator physical environment Reference original outcome).conjTranspose
          else 0 := by
  let combine := Chain.Blocks.chain_sequence_blocks_actual
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
    (services := services) (ctx := ctx) (allowAllocation := false)
    (FirstOutcome := Unit) (SecondOutcome := ResetOutcome (services := services) physical.frame)
    (physical.native (services := services) (Chain.Normal.program capacity))
    (physical.code (services := services) .multiplication)
    (Window.nativeRetainedRecord physical (Chain.Normal.program capacity))
    (returnedRecord (services := services) physical)
    (Window.nativeRetainedOperator physical (Chain.Normal.program capacity) environment)
    (branch (services := services) physical environment) environment
  have nativeLaw := Window.original_native_full_blocks (services := services) physical
    (Chain.Normal.program capacity) environment
  let firstBound := combine nativeLaw
  have callLaw := multiplication_code_blocks (services := services) physical environment
  have complete := firstBound (by
    intro nextReference nextHistory nextFinite nextState nextResult
    refine (callLaw nextReference nextState nextResult).trans ?_
    apply Finset.sum_congr rfl
    intro original _
    apply Finset.sum_congr rfl
    intro outcome _
    exact ite_decisions_irrel _ _ _ _)
  exact complete Reference state result

/-- The actual temporary-enable clear follows that same complete two-child program. -/
def normalClearCode : Circuit (Control.model services) ctx ctx false :=
  (normalPairCode (services := services) physical).seq
    (physical.native
      (Window.Enable.program capacity physical.stream physical.width physical.widthBound))

/-- Every native and measured path is retained after the actual final clear. -/
def normalClearRecord {History : Type}
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (outcome : (Unit × ResetOutcome (services := services) physical.frame) × Unit) :
    Store ctx × (services.HiddenState ×
      (History × (normalClearCode (services := services) physical).Path)) :=
  Chain.Blocks.sequenceRecord (services := services) (normalPairCode (services :=
    services) physical)
    (physical.native
      (Window.Enable.program capacity physical.stream physical.width physical.widthBound))
    (normalPairRecord (services := services) physical)
    (Window.nativeRetainedRecord physical
      (Window.Enable.program capacity physical.stream physical.width physical.widthBound))
    original outcome

/-- The final native matrix acts on the real complete multiplication return. -/
def normalClearOperator (environment : (Control.model services).Environment)
    {History : Type} (Reference : Register)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (outcome : (Unit × ResetOutcome (services := services) physical.frame) × Unit) :
    HilbertOperator (ctx.register.prod Reference) :=
  Chain.Blocks.sequenceOperator (services := services) (normalPairCode (services :=
    services) physical)
    (normalPairRecord (services := services) physical)
    (normalPairOperator (services := services) physical environment)
    (Window.nativeRetainedOperator physical
      (Window.Enable.program capacity physical.stream physical.width physical.widthBound)
      environment) Reference original outcome

/-- The complete three-child code has every actual full-state, history and Reference block. -/
lemma normal_clear_code_blocks
    (environment : (Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (normalClearCode (services := services) physical).Path))) :
    (((normalClearCode (services := services) physical).execute environment Reference state).block
      result).matrix =
      ∑ original : Record.StageInput (ctx := ctx) (services := services) History,
        ∑ outcome : (Unit × ResetOutcome (services := services) physical.frame) × Unit,
          if normalClearRecord physical original outcome = result then
            normalClearOperator physical environment Reference original outcome *
              (state.block original).matrix *
              (normalClearOperator physical environment Reference original outcome).conjTranspose
          else 0 := by
  exact Chain.Blocks.chain_sequence_blocks_actual
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
    (services := services) (ctx := ctx) (allowAllocation := false) (normalPairCode
      (services := services) physical)
    (physical.native
      (Window.Enable.program capacity physical.stream physical.width physical.widthBound))
    (normalPairRecord (services := services) physical)
    (Window.nativeRetainedRecord physical
      (Window.Enable.program capacity physical.stream physical.width physical.widthBound))
    (normalPairOperator (services := services) physical environment)
    (Window.nativeRetainedOperator physical
      (Window.Enable.program capacity physical.stream physical.width physical.widthBound)
      environment) environment (normal_pair_code_blocks physical environment)
    (Window.original_native_full_blocks physical
      (Window.Enable.program capacity physical.stream physical.width physical.widthBound)
      environment) Reference state result

/-- The actual normal/Call matrix is the original complete operator, with exact phase. -/
lemma normal_pair_operator_original
    (environment : (Control.model services).Environment) (Reference : Register)
    {History : Type}
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) :
    normalPairOperator (services := services) (History := History) physical
        environment Reference original ((), path) =
      normalCallOperator (services := services) (History := History)
        physical environment Reference original path := by
  rfl

/-- The final native child has the same original complete operator, not only the same density. -/
lemma normal_clear_operator_original
    (environment : (Control.model services).Environment) (Reference : Register)
    {History : Type}
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) :
    normalClearOperator (services := services) (History := History) physical
        environment Reference original (((), path), ()) =
      normalClearCallOperator (services := services) (History := History)
        physical environment Reference original path := by
  rfl

/-- All original native paths, Call paths, hidden state and History survive reassociation. -/
lemma normal_clear_record_original
    {History : Type}
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) :
    normalClearRecord (services := services) (History := History) physical
        original (((), path), ()) =
      let next := normalClearCallReturned (services := services) (History := History)
        physical original path
      (next.1, (next.2.1, (next.2.2.1.1.1,
        ((next.2.2.1.1.2, next.2.2.1.2), next.2.2.2)))) := by
  rfl

end
end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
