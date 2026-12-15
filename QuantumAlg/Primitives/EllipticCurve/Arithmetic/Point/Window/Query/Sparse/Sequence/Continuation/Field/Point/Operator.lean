/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Coordinates
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Point

/-!
# The complete original Point operator on two arbitrary actual reset paths

Every real query return feeds the next true Store before its native and
measured action. The independent coordinate prediction uses the original
affine words on the original active domain, and the original words off it.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Inputs

private def fullPointWordOperatorCore
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (paths : source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1)
    (firstReset : Call.ResetOutcome (services := services) physical.frame)
    (third : source.Outcome (services := services) 2)
    (secondReset : Call.ResetOutcome (services := services) physical.frame)
    (exceptional : source.Outcome (services := services) 3)
    (fourth : source.Outcome (services := services) 4)
    (fifth : source.Outcome (services := services) 5) :
    HilbertOperator (ctx.register.prod Reference) := by
  let first := source.fullClearedRecord (services := services)
    physical original paths firstReset
  let second := Inputs.thirdCompleteReturned (services := services)
    physical source first third secondReset
  let tailOp := Inputs.pointTailOperator (services := services) physical source
    environment Reference second (Inputs.pointTailOutcome exceptional fourth fifth)
  let middleOp := Inputs.thirdCompleteCallAtStore (services := services)
    physical source environment Reference first.1 third secondReset
  let firstOp := source.fullClearedOperator (services := services)
    physical environment Reference original paths firstReset
  let combined := HMul.hMul
    (α := HilbertOperator (ctx.register.prod Reference))
    (β := HilbertOperator (ctx.register.prod Reference))
    (γ := HilbertOperator (ctx.register.prod Reference)) tailOp middleOp
  exact HMul.hMul
    (α := HilbertOperator (ctx.register.prod Reference))
    (β := HilbertOperator (ctx.register.prod Reference))
    (γ := HilbertOperator (ctx.register.prod Reference)) combined firstOp

/-- Naming either complete Call path changes no native, measured or returned operator. -/
private lemma full_point_word_operator_core_direct
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (paths : source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1)
    (firstSeed : Raw capacity) (firstNamed : Fin (2 ^ capacity))
    (third : source.Outcome (services := services) 2)
    (secondSeed : Raw capacity) (secondNamed : Fin (2 ^ capacity))
    (exceptional : source.Outcome (services := services) 3)
    (fourth : source.Outcome (services := services) 4)
    (fifth : source.Outcome (services := services) 5) :
    fullPointWordOperatorCore (services := services) physical source
      environment Reference original paths
      (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
        physical.sameWires (resultWord (Nat.le_refl capacity) .numerator)
        firstNamed firstSeed) third
      (Call.Sparse.Multiplication.multiplicationOutcomePath (services := services)
        physical secondSeed secondNamed) exceptional fourth fifth =
      Inputs.firstCompletePointWordOperator (services := services) physical source
        environment Reference original paths firstSeed firstNamed third secondSeed secondNamed
        exceptional fourth fifth  := by
  rfl

end Query.Sparse.Inputs

namespace Query.Sparse.Source.WindowProgramData

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel}

/-- The complete real operator preserves the two arbitrary measured Call paths. -/
private def fullPointWordOperator
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (paths : data.source.Outcome (services := services) 0 ×
      data.source.Outcome (services := services) 1)
    (firstReset : Call.ResetOutcome (services := services) data.physical.frame)
    (third : data.source.Outcome (services := services) 2)
    (secondReset : Call.ResetOutcome (services := services) data.physical.frame)
    (exceptional : data.source.Outcome (services := services) 3)
    (fourth : data.source.Outcome (services := services) 4)
    (fifth : data.source.Outcome (services := services) 5) :
    HilbertOperator (ctx.register.prod Reference) := by
  exact Inputs.fullPointWordOperatorCore (services := services) data.physical data.source
    environment Reference original paths firstReset third secondReset exceptional fourth fifth

/-- The output words depend only on the original mathematical active/off specification. -/
private def pointPredictionWords {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    (math : FixedWindowColumnMathData curve count Branch) :
    Fin (2 ^ capacity) × Fin (2 ^ capacity) :=
  if math.selection math.branch math.step then
    Inputs.pointAdditionWords curve math.first math.selected
  else (coordinateWord curve math.first.x, coordinateWord curve math.first.y)

/-- The full original complex coefficient multiplies the clean independent output words. -/
private def pointPredictionVector {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    (math : FixedWindowColumnMathData curve count Branch) (Reference : Register)
    (reference : Reference.Index) : HilbertVector (ctx.register.prod Reference) :=
  let words := pointPredictionWords math
  Inputs.originalPointWordAmplitude capacity •
    Call.Sparse.Division.vector data.physical
      (Seed.blank words.1 words.2 (Inputs.firstDivisionControls math.control math.work)
        (math.address, 0)) (Reference := Reference) reference

/-- The original named whole Point acts on the same full local and Reference input vector. -/
private def namedPointActionVector
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (paths : data.source.Outcome (services := services) 0 ×
      data.source.Outcome (services := services) 1)
    (firstSeed : Raw capacity) (firstNamed : Fin (2 ^ capacity))
    (third : data.source.Outcome (services := services) 2)
    (secondSeed : Raw capacity) (secondNamed : Fin (2 ^ capacity))
    (exceptional : data.source.Outcome (services := services) 3)
    (fourth : data.source.Outcome (services := services) 4)
    (fifth : data.source.Outcome (services := services) 5)
    (initial : Raw capacity) (reference : Reference.Index) :
    HilbertVector (ctx.register.prod Reference) :=
  HilbertOperator.applyVec
    (Inputs.firstCompletePointWordOperator (services := services) data.physical data.source
      environment Reference original paths firstSeed firstNamed third secondSeed secondNamed
      exceptional fourth fifth)
    (input_query_vector data.source Reference reference initial)

end Query.Sparse.Source.WindowProgramData
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
