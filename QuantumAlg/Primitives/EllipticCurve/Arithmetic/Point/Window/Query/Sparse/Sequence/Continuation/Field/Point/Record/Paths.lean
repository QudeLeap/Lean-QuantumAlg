/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Paths
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Tail
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Multiplication.Code

/-! # Complete histories of the first, third, multiplication and final point records

Each chronological record retains the native and measured paths of its own code.
Their construction is independent of the later equalities between returned stores.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Inputs

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
  {services : ClassicalOracleModel}

private def pointFirstRecord {History : Type}
    (original : Prod (Store ctx) (Prod services.HiddenState History))
    (outcome : (source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1) ×
        Call.ResetOutcome (services := services) physical.frame) :
    Store ctx × (services.HiddenState ×
      (History × (source.clearedDivisionCode physical (services := services)).Path)) :=
  source.fullClearedRecord (services := services) physical original outcome.1 outcome.2

private def pointThirdRecord {History : Type}
    (original : Prod (Store ctx) (Prod services.HiddenState History))
    (outcome : ((source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1) ×
        Call.ResetOutcome (services := services) physical.frame) ×
      source.Outcome (services := services) 2) :
    Store ctx × (services.HiddenState ×
      (History × ((source.clearedDivisionCode physical (services := services)).seq
        (source.code params physical.within (services := services) 2)).Path)) :=
  Chain.Blocks.sequenceRecord (services := services)
    (source.clearedDivisionCode physical (services := services))
    (source.code params physical.within (services := services) 2)
    (pointFirstRecord physical source)
    (Instrument.retainedRecord (services := services)
      (source.record params physical.within (services := services) 2)) original outcome

private def pointMultiplicationRecord {History : Type}
    (original : Prod (Store ctx) (Prod services.HiddenState History))
    (outcome : (((source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1) ×
        Call.ResetOutcome (services := services) physical.frame) ×
      source.Outcome (services := services) 2) ×
      (Unit × (Unit × ((Unit × Call.ResetOutcome (services := services) physical.frame) ×
        Unit)))) :
    Store ctx × (services.HiddenState ×
      (History × (((source.clearedDivisionCode physical (services := services)).seq
        (source.code params physical.within (services := services) 2)).seq
          (enabledSquareCallCode (services := services) physical)).Path)) :=
  Chain.Blocks.sequenceRecord (services := services)
    ((source.clearedDivisionCode physical (services := services)).seq
      (source.code params physical.within (services := services) 2))
    (enabledSquareCallCode (services := services) physical)
    (pointThirdRecord physical source) (enabledSquareCallRecord (services := services) physical)
    original outcome

private def pointCompleteRecord {History : Type}
    (original : Prod (Store ctx) (Prod services.HiddenState History))
    (outcome : ((((source.Outcome (services := services) 0 ×
      source.Outcome (services := services) 1) ×
        Call.ResetOutcome (services := services) physical.frame) ×
      source.Outcome (services := services) 2) ×
      (Unit × (Unit × ((Unit × Call.ResetOutcome (services := services) physical.frame) ×
        Unit)))) × ((source.Outcome (services := services) 3 × Unit) ×
          (source.Outcome (services := services) 4 ×
            (source.Outcome (services := services) 5 × Unit)))) :
    Store ctx × (services.HiddenState ×
      (History × ((((source.clearedDivisionCode physical (services := services)).seq
        (source.code params physical.within (services := services) 2)).seq
          (enabledSquareCallCode (services := services) physical)).seq
            (pointTailCode (services := services) physical source)).Path)) :=
  Chain.Blocks.sequenceRecord (services := services)
    (((source.clearedDivisionCode physical (services := services)).seq
      (source.code params physical.within (services := services) 2)).seq
        (enabledSquareCallCode (services := services) physical))
    (pointTailCode (services := services) physical source)
    (pointMultiplicationRecord physical source) (pointTailRecord (services := services) physical
      source) original outcome

private lemma point_enabled_square_record_store {History : Type}
    (original : Prod (Store ctx) (Prod services.HiddenState History))
    (reset : Call.ResetOutcome (services := services) physical.frame) :
    (enabledSquareCallRecord (services := services) physical original
      ((), ((), (((), reset), ())))).1 =
      (Call.Sparse.Multiplication.normalClearCallReturned
        (services := services) physical original reset).1 := by
  rfl

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
