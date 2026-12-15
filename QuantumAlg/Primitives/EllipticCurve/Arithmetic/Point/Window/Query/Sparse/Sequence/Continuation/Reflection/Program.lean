/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Normal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Reflection.Sparse.Program
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Code

/-!
# The actual right-associated native reflection group

These are the original Enable, inverse Normal, Sparse reflection and
Enable instructions, in that order on the same complete bank. Actual
store records preserve every one of their four separate Unit paths.
The existing deterministic unitary-record law composes them internally;
no caller supplies a child execution certificate or a clean-work premise.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section
open Execution
open MeasuredUncompute.Recompute

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) {services : ClassicalOracleModel}

/-- Keep these same actual children in the original right-associated order. -/
def reflectionClearCode : Circuit (Call.Control.model services) ctx ctx false :=
  (Reflection.Sparse.code params physical.within (services := services) physical).seq
    (physical.native (services := services) (Enable.program capacity physical.stream
    physical.width physical.widthBound))

/-- Both children keep their complete real paths and the second child's actual next Store. -/
def reflectionClearRecord (store : Store ctx) :
    Store ctx × (reflectionClearCode (services := services) physical).Path :=
  Circuit.sequenceStoreRecord (Reflection.Sparse.code params physical.within (services :=
    services) physical) (physical.native (services := services) (Enable.program capacity
    physical.stream physical.width physical.widthBound))
    (Reflection.Sparse.record params physical.within (services := services) physical)
      (physical.nativeRecord (services := services) (Enable.program capacity
      physical.stream physical.width physical.widthBound)) store

/-- The actual second operator is evaluated at the actual first returned Store. -/
def reflectionClearOperator (environment : (Call.Control.model services).Environment) :
    Store ctx → UnitaryOperator ctx.register :=
  fun store => (physical.nativeOperator (services := services) (Enable.program capacity
    physical.stream physical.width physical.widthBound) environment)
    ((Reflection.Sparse.record params physical.within (services := services) physical)
    store).1 * (fun _ => (Reflection.Sparse.native params physical.within physical).matrix
    environment.quantum) store

/-- The complete actual group retains the original Hidden, History and arbitrary Reference. -/
lemma reflectionClear_hasRecord (environment : (Call.Control.model services).Environment) :
    Hybrid.HasRecord (reflectionClearCode (services := services) physical)
      (reflectionClearRecord (services := services) physical)
      (reflectionClearOperator (services := services) physical environment) environment := by
  exact Hybrid.HasRecord.seq (Reflection.Sparse.code params physical.within (services :=
    services) physical) (physical.native (services := services) (Enable.program capacity
    physical.stream physical.width physical.widthBound))
    (Reflection.Sparse.record params physical.within (services := services) physical)
      (physical.nativeRecord (services := services) (Enable.program capacity
      physical.stream physical.width physical.widthBound)) (fun _ =>
      (Reflection.Sparse.native params physical.within physical).matrix
      environment.quantum) (physical.nativeOperator (services := services) (Enable.program
      capacity physical.stream physical.width physical.widthBound) environment) environment
    (Reflection.Sparse.code_execute (services := services) params physical.within physical
      environment) (physical.native_hasRecord (services := services) (Enable.program
      capacity physical.stream physical.width physical.widthBound) environment)

/-- Keep these same actual children in the original right-associated order. -/
def normalReflectionCode : Circuit (Call.Control.model services) ctx ctx false :=
  (physical.native (services := services) (Chain.Normal.inverseProgram capacity)).seq
    (reflectionClearCode (services := services) physical)

/-- Both children keep their complete real paths and the second child's actual next Store. -/
def normalReflectionRecord (store : Store ctx) :
    Store ctx × (normalReflectionCode (services := services) physical).Path :=
  Circuit.sequenceStoreRecord (physical.native (services := services)
    (Chain.Normal.inverseProgram capacity)) (reflectionClearCode (services := services) physical)
    (physical.nativeRecord (services := services) (Chain.Normal.inverseProgram capacity))
      (reflectionClearRecord (services := services) physical) store

/-- The actual second operator is evaluated at the actual first returned Store. -/
def normalReflectionOperator (environment : (Call.Control.model services).Environment) :
    Store ctx → UnitaryOperator ctx.register :=
  fun store => (reflectionClearOperator (services := services) physical environment)
    ((physical.nativeRecord (services := services) (Chain.Normal.inverseProgram capacity))
    store).1 * (physical.nativeOperator (services := services)
    (Chain.Normal.inverseProgram capacity) environment) store

/-- The complete actual group retains the original Hidden, History and arbitrary Reference. -/
lemma normalReflection_hasRecord (environment : (Call.Control.model services).Environment) :
    Hybrid.HasRecord (normalReflectionCode (services := services) physical)
      (normalReflectionRecord (services := services) physical)
      (normalReflectionOperator (services := services) physical environment) environment := by
  exact Hybrid.HasRecord.seq (physical.native (services := services)
    (Chain.Normal.inverseProgram capacity)) (reflectionClearCode (services := services) physical)
    (physical.nativeRecord (services := services) (Chain.Normal.inverseProgram capacity))
      (reflectionClearRecord (services := services) physical) (physical.nativeOperator
      (services := services) (Chain.Normal.inverseProgram capacity) environment)
      (reflectionClearOperator (services := services) physical environment) environment
    (physical.native_hasRecord (services := services) (Chain.Normal.inverseProgram
      capacity) environment) (reflectionClear_hasRecord (services := services) physical environment)

/-- Keep these same actual children in the original right-associated order. -/
def controlledReflectionCode : Circuit (Call.Control.model services) ctx ctx false :=
  (physical.native (services := services) (Enable.program capacity physical.stream
    physical.width physical.widthBound)).seq (normalReflectionCode (services := services) physical)

/-- Both children keep their complete real paths and the second child's actual next Store. -/
def controlledReflectionRecord (store : Store ctx) :
    Store ctx × (controlledReflectionCode (services := services) physical).Path :=
  Circuit.sequenceStoreRecord (physical.native (services := services) (Enable.program
    capacity physical.stream physical.width physical.widthBound)) (normalReflectionCode
    (services := services) physical)
    (physical.nativeRecord (services := services) (Enable.program capacity physical.stream
      physical.width physical.widthBound)) (normalReflectionRecord (services := services)
      physical) store

/-- The actual second operator is evaluated at the actual first returned Store. -/
def controlledReflectionOperator (environment : (Call.Control.model services).Environment) :
    Store ctx → UnitaryOperator ctx.register :=
  fun store => (normalReflectionOperator (services := services) physical environment)
    ((physical.nativeRecord (services := services) (Enable.program capacity
    physical.stream physical.width physical.widthBound)) store).1 *
    (physical.nativeOperator (services := services) (Enable.program capacity
    physical.stream physical.width physical.widthBound) environment) store

/-- The complete actual group retains the original Hidden, History and arbitrary Reference. -/
lemma controlledReflection_hasRecord (environment : (Call.Control.model services).Environment) :
    Hybrid.HasRecord (controlledReflectionCode (services := services) physical)
      (controlledReflectionRecord (services := services) physical)
      (controlledReflectionOperator (services := services) physical environment) environment := by
  exact Hybrid.HasRecord.seq (physical.native (services := services) (Enable.program
    capacity physical.stream physical.width physical.widthBound)) (normalReflectionCode
    (services := services) physical)
    (physical.nativeRecord (services := services) (Enable.program capacity physical.stream
      physical.width physical.widthBound)) (normalReflectionRecord (services := services)
      physical) (physical.nativeOperator (services := services) (Enable.program capacity
      physical.stream physical.width physical.widthBound) environment)
      (normalReflectionOperator (services := services) physical environment) environment
    (physical.native_hasRecord (services := services) (Enable.program capacity
      physical.stream physical.width physical.widthBound) environment)
      (normalReflection_hasRecord (services := services) physical environment)

/-- All four actual native instructions preserve the complete caller Store. -/
lemma controlledReflectionRecord_store (store : Store ctx) :
    (controlledReflectionRecord (services := services) physical store).1 = store := rfl

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
