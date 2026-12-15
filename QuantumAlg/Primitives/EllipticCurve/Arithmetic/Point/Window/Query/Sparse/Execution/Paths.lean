/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Columns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Blocks

/-! # Actual data of the sparse complete returned-matrix family. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution
noncomputable section

namespace Query.Sparse.Inputs
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (input : Inputs capacity ctx)
    {services : ClassicalOracleModel}

def twoQueryRecord (store : Store ctx)
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1) :
    Store ctx × (input.twoQueryCode physical (services := services)).Path :=
  Instrument.sequenceRetainedRecord
    (input.code params physical.within 0) (input.code params physical.within 1)
    (input.record params physical.within 0) (input.record params physical.within 1)
    store paths.1 paths.2

def enabledQueryOperator (environment : (Call.Control.model services).Environment)
    (Reference : Register) (store : Store ctx)
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1) :
    HilbertOperator (ctx.register.prod Reference) :=
  (UnitaryOperator.prodTensor
    (physical.nativeOperator
      (Enable.program capacity physical.stream physical.width physical.widthBound)
      environment (input.twoQueryRecord physical store paths).1)
    (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
      (input.operator params physical.within 1 environment Reference
        (input.record params physical.within 0 store paths.1).1 paths.2 *
        input.operator params physical.within 0 environment Reference store paths.1)

def enabledQueryRecord (store : Store ctx)
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1) :
    Store ctx × (input.enabledQueryCode physical (services := services)).Path :=
  Circuit.sequenceStoreRecord (input.twoQueryCode physical)
    (physical.native (Enable.program capacity physical.stream physical.width physical.widthBound))
    (fun store => input.twoQueryRecord physical store paths)
    (physical.nativeRecord
      (Enable.program capacity physical.stream physical.width physical.widthBound)) store

def enabledQueryOriginal {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1) :
    Store ctx × (services.HiddenState ×
      (History × (input.enabledQueryCode physical (services := services)).Path)) :=
  Instrument.retainedRecord (fun store (_ : Unit) =>
    input.enabledQueryRecord physical store paths) original ()

def fullDivisionRecord {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1)
    (outcome : Call.ResetOutcome (services := services) physical.frame) :
    Store ctx × (services.HiddenState ×
      (History × (input.enabledDivisionCode physical (services := services)).Path)) :=
  let actual := Call.Record.stageCompleteRecord physical.frame
    (Call.Sparse.Blocks.head physical .division) (Call.Sparse.Blocks.last physical .division)
    (physical.beforeRecord .division) (physical.tailRecord .division)
    (input.enabledQueryOriginal physical original paths) outcome
  (actual.1, (actual.2.1, (actual.2.2.1.1, (actual.2.2.1.2, actual.2.2.2))))

def fullClearedRecord {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1)
    (outcome : Call.ResetOutcome (services := services) physical.frame) :
    Store ctx × (services.HiddenState ×
      (History × (input.clearedDivisionCode physical (services := services)).Path)) :=
  let actual := input.fullDivisionRecord physical original paths outcome
  let last := physical.nativeRecord
    (Enable.inverseProgram capacity physical.stream physical.width physical.widthBound) actual.1
  (last.1, (actual.2.1, (actual.2.2.1, (actual.2.2.2, last.2))))

def fullDivisionOperator {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1)
    (outcome : Call.ResetOutcome (services := services) physical.frame) :
    HilbertOperator (ctx.register.prod Reference) :=
  Call.Sparse.Division.branch physical environment Reference
    (input.enabledQueryOriginal physical original paths) outcome *
      input.enabledQueryOperator physical environment Reference original.1 paths

def fullClearedOperator {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1)
    (outcome : Call.ResetOutcome (services := services) physical.frame) :
    HilbertOperator (ctx.register.prod Reference) :=
  (UnitaryOperator.prodTensor
    (physical.nativeOperator
      (Enable.inverseProgram capacity physical.stream physical.width physical.widthBound)
      environment (input.fullDivisionRecord physical original paths outcome).1)
    (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
      input.fullDivisionOperator physical environment Reference original paths outcome

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
