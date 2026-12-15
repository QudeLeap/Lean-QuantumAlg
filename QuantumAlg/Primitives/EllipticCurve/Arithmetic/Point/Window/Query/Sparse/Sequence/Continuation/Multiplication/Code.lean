/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module



import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Execution
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Square.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Execution.Native
import all QuantumAlg.Util.Logic.Ite

/-!
# The actual selected square precedes the full measured multiplication suffix

Every child is an original fixed program on the same ambient bank. Its
full block equation is supplied internally by its accepted actual native
or measured interpreter. Both native Unit paths and the full measured
reset path survive each chronological record and matrix multiplication.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution
open scoped BigOperators
attribute [local instance] Classical.decEq
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) {services : ClassicalOracleModel}

/-- The actual negative-square instruction precedes the same complete normal/Call/clear suffix. -/
def squareCallCode : Circuit (Call.Control.model services) ctx ctx false :=
  (physical.native (services := services) (SubtractSquare.program physical)).seq
    (Call.Sparse.Multiplication.normalClearCode (services := services) physical)

/-- Keep this native path and every following actual path beside the complete old record. -/
def squareCallRecord {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (outcome : Unit × ((Unit × Call.ResetOutcome (services := services) physical.frame) × Unit)) :
    Store ctx × (services.HiddenState ×
      (History × (squareCallCode (services := services) physical).Path)) :=
  Chain.Blocks.sequenceRecord (services := services)
    (FirstOutcome := Unit) (SecondOutcome := (Unit × Call.ResetOutcome (services :=
      services) physical.frame) × Unit)
    (physical.native (services := services) (SubtractSquare.program physical))
      (Call.Sparse.Multiplication.normalClearCode (services := services) physical)
    (nativeRetainedRecord (services := services) physical (SubtractSquare.program physical))
    (Call.Sparse.Multiplication.normalClearRecord (services := services) physical) original outcome

/-- Multiply the following actual matrix at the real native return by this native matrix. -/
def squareCallOperator (environment : (Call.Control.model services).Environment)
    {History : Type} (Reference : Register)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (outcome : Unit × ((Unit × Call.ResetOutcome (services := services) physical.frame) ×
      Unit)) : HilbertOperator (ctx.register.prod Reference) :=
  Chain.Blocks.sequenceOperator (services := services)
    (FirstOutcome := Unit) (SecondOutcome := (Unit × Call.ResetOutcome (services :=
      services) physical.frame) × Unit)
    (physical.native (services := services) (SubtractSquare.program physical))
    (nativeRetainedRecord (services := services) physical (SubtractSquare.program physical))
    (nativeRetainedOperator (services := services) physical (SubtractSquare.program
      physical) environment)
    (Call.Sparse.Multiplication.normalClearOperator (services := services) physical
      environment) Reference original outcome

/-- Every original full-state block follows these actual composed records and operators. -/
lemma square_call_code_blocks
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (squareCallCode (services := services) physical).Path))) :
    (((squareCallCode (services := services) physical).execute environment Reference state).block
      result).matrix =
      ∑ original : Call.Record.StageInput (ctx := ctx) (services := services) History,
        ∑ outcome : Unit × ((Unit × Call.ResetOutcome (services := services)
          physical.frame) × Unit),
          if squareCallRecord (services := services) physical original outcome = result then
            squareCallOperator physical environment Reference original outcome *
              (state.block original).matrix *
              (squareCallOperator physical environment Reference original outcome).conjTranspose
          else 0 := by
  let combine := Chain.Blocks.chain_sequence_blocks_actual
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
    (services := services) (ctx := ctx) (allowAllocation := false)
    (FirstOutcome := Unit) (SecondOutcome := (Unit × Call.ResetOutcome (services :=
      services) physical.frame) × Unit)
    (physical.native (services := services) (SubtractSquare.program physical))
      (Call.Sparse.Multiplication.normalClearCode (services := services) physical)
    (nativeRetainedRecord (services := services) physical (SubtractSquare.program physical))
    (Call.Sparse.Multiplication.normalClearRecord (services := services) physical)
    (nativeRetainedOperator (services := services) physical (SubtractSquare.program
      physical) environment)
    (Call.Sparse.Multiplication.normalClearOperator (services := services) physical
      environment) environment
  have firstLaw := original_native_full_blocks (services := services) physical
    (SubtractSquare.program physical) environment
  have secondLaw := Call.Sparse.Multiplication.normal_clear_code_blocks (services :=
    services) physical environment
  let firstBound := combine firstLaw
  have complete := firstBound secondLaw
  have applied := @complete Reference History historyFinite state result
  exact applied

/-- The real temporary-enable computation precedes the actual selected square and measured
suffix. -/
def enabledSquareCallCode : Circuit (Call.Control.model services) ctx ctx false :=
  (physical.native (services := services) (Enable.program capacity physical.stream
    physical.width physical.widthBound)).seq (squareCallCode (services := services) physical)

/-- Keep this native path and every following actual path beside the complete old record. -/
def enabledSquareCallRecord {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (outcome : Unit × (Unit × ((Unit × Call.ResetOutcome (services := services)
      physical.frame) × Unit))) :
    Store ctx × (services.HiddenState ×
      (History × (enabledSquareCallCode (services := services) physical).Path)) :=
  Chain.Blocks.sequenceRecord (services := services)
    (FirstOutcome := Unit) (SecondOutcome := Unit × ((Unit × Call.ResetOutcome (services
      := services) physical.frame) × Unit))
    (physical.native (services := services) (Enable.program capacity physical.stream
      physical.width physical.widthBound)) (squareCallCode (services := services) physical)
    (nativeRetainedRecord (services := services) physical (Enable.program capacity
      physical.stream physical.width physical.widthBound))
    (squareCallRecord (services := services) physical) original outcome

/-- Multiply the following actual matrix at the real native return by this native matrix. -/
def enabledSquareCallOperator (environment : (Call.Control.model services).Environment)
    {History : Type} (Reference : Register)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (outcome : Unit × (Unit × ((Unit × Call.ResetOutcome (services := services)
      physical.frame) × Unit))) : HilbertOperator (ctx.register.prod Reference) :=
  Chain.Blocks.sequenceOperator (services := services)
    (FirstOutcome := Unit) (SecondOutcome := Unit × ((Unit × Call.ResetOutcome (services
      := services) physical.frame) × Unit))
    (physical.native (services := services) (Enable.program capacity physical.stream
      physical.width physical.widthBound))
    (nativeRetainedRecord (services := services) physical (Enable.program capacity
      physical.stream physical.width physical.widthBound))
    (nativeRetainedOperator (services := services) physical (Enable.program capacity
      physical.stream physical.width physical.widthBound) environment)
    (squareCallOperator (services := services) physical environment) Reference original outcome

/-- Every original full-state block follows these actual composed records and operators. -/
lemma enabled_square_call_code_blocks
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (enabledSquareCallCode (services := services) physical).Path))) :
    (((enabledSquareCallCode (services := services) physical).execute environment
      Reference state).block
      result).matrix =
      ∑ original : Call.Record.StageInput (ctx := ctx) (services := services) History,
        ∑ outcome : Unit × (Unit × ((Unit × Call.ResetOutcome (services := services)
          physical.frame) × Unit)),
          if enabledSquareCallRecord (services := services) physical original outcome = result then
            enabledSquareCallOperator physical environment Reference original outcome *
              (state.block original).matrix *
              (enabledSquareCallOperator physical environment Reference original
                outcome).conjTranspose
          else 0 := by
  dsimp only [Call.Control.model, ExecutionModel.kind]
  dsimp only [enabledSquareCallCode, enabledSquareCallRecord, enabledSquareCallOperator]
  let combine := Chain.Blocks.chain_sequence_blocks_actual
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
    (services := services) (ctx := ctx) (allowAllocation := false)
    (FirstOutcome := Unit) (SecondOutcome := Unit × ((Unit × Call.ResetOutcome (services
      := services) physical.frame) × Unit))
    (physical.native (services := services) (Enable.program capacity physical.stream
      physical.width physical.widthBound)) (squareCallCode (services := services) physical)
    (nativeRetainedRecord (services := services) physical (Enable.program capacity
      physical.stream physical.width physical.widthBound))
    (squareCallRecord (services := services) physical)
    (nativeRetainedOperator (services := services) physical (Enable.program capacity
      physical.stream physical.width physical.widthBound) environment)
    (squareCallOperator (services := services) physical environment) environment
  have firstLaw := original_native_full_blocks (services := services) physical
    (Enable.program capacity physical.stream physical.width physical.widthBound) environment
  have secondLaw := square_call_code_blocks (services := services) physical environment
  let firstBound := combine firstLaw
  have complete := firstBound secondLaw
  exact @complete Reference History historyFinite state result

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
