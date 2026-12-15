/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Native

/-!
# Complete records of the actual point-control envelope

The two fixed native transfers surround the real child execution. Its next
Store and complete path remain inside the actual chronological path, while
its operator acts between the two genuinely placed native matrices. The
same composition retains arbitrary Reference, service state and old history.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Control

noncomputable section

open Execution
open MeasuredUncompute.Recompute

variable (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {allowAllocation : Bool}
  (placement : Placement capacity ctx) (mode : Mode)
  (body : Circuit (model services) ctx ctx allowAllocation)
  (bodyRecord : Store ctx → Store ctx × body.Path)

/-- The two actual Unit paths enclose the child's real Store update and complete path. -/
def record : Store ctx → Store ctx ×
    (code capacity stream width bounded placement mode body).Path :=
  Circuit.sequenceStoreRecord
    (native capacity placement (before capacity stream width bounded mode))
    (body.seq (native capacity placement (after capacity stream width bounded mode)))
    (Hybrid.nativeRecord (services := services) (allowAllocation := allowAllocation)
      (placed capacity placement (before capacity stream width bounded mode)))
    (Circuit.sequenceStoreRecord body
      (native capacity placement (after capacity stream width bounded mode)) bodyRecord
      (Hybrid.nativeRecord (services := services) (allowAllocation := allowAllocation)
        (placed capacity placement (after capacity stream width bounded mode))))

/-- The actual outer record changes Store exactly as its executed child does. -/
lemma record_store (store : Store ctx) :
    (record capacity stream width bounded placement mode body bodyRecord store).1 =
      (bodyRecord store).1 := rfl

/-- The real chronological path keeps both native Unit observations and every child observation. -/
lemma record_path (store : Store ctx) :
    (record capacity stream width bounded placement mode body bodyRecord store).2 =
      ((), ((bodyRecord store).2, ())) := rfl

variable (bodyOperator : Store ctx → UnitaryOperator ctx.register)
  (environment : (model services).Environment)

/-- The complete operator uses the actual two physical transfers around the real child operator. -/
def operator (store : Store ctx) : UnitaryOperator ctx.register :=
  (placed capacity placement (after capacity stream width bounded mode)).matrix
      environment.quantum *
    bodyOperator store *
      (placed capacity placement (before capacity stream width bounded mode)).matrix
        environment.quantum

/-- The real child record composes on every subnormalized joint quantum-classical state. -/
lemma code_hasRecord (actual : Hybrid.HasRecord body bodyRecord bodyOperator environment) :
    Hybrid.HasRecord (code capacity stream width bounded placement mode body)
      (record capacity stream width bounded placement mode body bodyRecord)
      (operator capacity stream width bounded placement mode bodyOperator environment)
      environment := by
  let beforeCode : Circuit (model services) ctx ctx allowAllocation :=
    native capacity placement (before capacity stream width bounded mode)
  let afterCode : Circuit (model services) ctx ctx allowAllocation :=
    native capacity placement (after capacity stream width bounded mode)
  let beforeRecord : Store ctx → Store ctx × beforeCode.Path :=
    Hybrid.nativeRecord (services := services) (allowAllocation := allowAllocation)
      (placed capacity placement (before capacity stream width bounded mode))
  let afterRecord : Store ctx → Store ctx × afterCode.Path :=
    Hybrid.nativeRecord (services := services) (allowAllocation := allowAllocation)
      (placed capacity placement (after capacity stream width bounded mode))
  let beforeOperator : Store ctx → UnitaryOperator ctx.register := fun _ =>
    (placed capacity placement (before capacity stream width bounded mode)).matrix
      environment.quantum
  let afterOperator : Store ctx → UnitaryOperator ctx.register := fun _ =>
    (placed capacity placement (after capacity stream width bounded mode)).matrix
      environment.quantum
  have beforeEquation : Hybrid.HasRecord beforeCode beforeRecord beforeOperator environment :=
    Hybrid.native_hasRecord (services := services) (allowAllocation := allowAllocation)
      (placed capacity placement (before capacity stream width bounded mode)) environment
  have afterEquation : Hybrid.HasRecord afterCode afterRecord afterOperator environment :=
    Hybrid.native_hasRecord (services := services) (allowAllocation := allowAllocation)
      (placed capacity placement (after capacity stream width bounded mode)) environment
  have tail := Hybrid.HasRecord.seq body afterCode bodyRecord afterRecord
    bodyOperator afterOperator environment actual afterEquation
  exact Hybrid.HasRecord.seq beforeCode (body.seq afterCode) beforeRecord
    (Circuit.sequenceStoreRecord body afterCode bodyRecord afterRecord)
    beforeOperator (fun store => afterOperator (bodyRecord store).1 * bodyOperator store)
    environment beforeEquation tail

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Control
