/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime
import all QuantumAlg.Components.Classical.EllipticCurve.Input.References

/-!
# Paid scalar multiplication from the complete classical input

The modulus is copied once into a real writable lexical cell. The curve
coefficient, generator, and scalar are read from their actual caller storage.
A retained-result entry allocates its point destination before using the same
program, so its output cannot overwrite any of those original operands.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime.Input

open Execution ClassicalWorkspace

noncomputable section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width capacity scalarWidth : Nat}

/-- Structural most-significant-first reads of the actual stored scalar word. -/
def scalarBits (scalar : CInputRef ctx (.unsignedWord scalarWidth)) :
    CInputRef ctx (.fixedVector scalarWidth .bit) :=
  .fixedVector fun index => .wordBitGet scalar index

/-- A structural bit vector cannot introduce a storage identity absent from its scalar. -/
lemma scalarBits_separate (scalar : CInputRef ctx (.unsignedWord scalarWidth))
    (key : StorageKey) (separate : key ∉ scalar.storageKeys) :
    key ∉ (scalarBits scalar).storageKeys := by
  change key ∉ (List.ofFn (fun _index : Fin scalarWidth => scalar.storageKeys)).flatten
  intro present
  obtain ⟨keys, member, contained⟩ := List.mem_flatten.mp present
  obtain ⟨_index, rfl⟩ := List.mem_ofFn.mp member
  exact separate contained

/-- The live writable modulus is the sole additional caller-operand cell. -/
def modulusShapes (width : Nat) : List CShape := [.unsignedWord (width + 1)]

/-- One actual native copy supplies the writable modulus required by runtime arithmetic. -/
def loadOp (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) :
    ClassicalOp (.unsignedWord (width + 1)) (.unsignedWord (width + 1)) ctx ctx :=
  .wordUnary .copy (width + 1) ctx (EllipticCurve.Input.modulusRef input) modulus

/-- The actual fresh point context retains the complete original caller. -/
abbrev resultCtx (ctx : RuntimeCtx kind) (width : Nat) : RuntimeCtx kind :=
  ctx.addRetained ctx.canonicalFreshKey (PointShape width) ctx.canonicalFreshKey_fresh

/-- The result is the actual newly retained nominal point cell. -/
def resultRef (ctx : RuntimeCtx kind) (width : Nat) :
    CWriteRef (resultCtx ctx width) (PointShape width) :=
  CWriteRef.retainedHead ctx ctx.canonicalFreshKey (PointShape width) ctx.canonicalFreshKey_fresh

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

/-- The paid modulus copy precedes the one common scalar multiplication program. -/
def body (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth))
    (output : CWriteRef ctx (PointShape width)) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (loadOp input modulus))
    (Runtime.scalarInto modulus (EllipticCurve.Input.coefficientARef input) (scalarBits scalar)
      (EllipticCurve.Input.generatorRef input) output)

/-- Allocate and release the real writable modulus around the full scalar fold. -/
def into (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth))
    (output : CWriteRef ctx (PointShape width)) : Circuit model ctx ctx :=
  withCells ctx (modulusShapes width) fun cells _ transport _ =>
    body (transport.liftInput input) cells.head.ref (transport.liftInput scalar)
      (transport.liftWrite output)

/-- Fresh result allocation derives separation from both actual original inputs. -/
def retained (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth)) :
    Circuit model ctx (resultCtx ctx width) :=
  .seq (.retain ctx ctx.canonicalFreshKey (PointShape width) ctx.canonicalFreshKey_fresh)
    (into (input.underRetained ctx.canonicalFreshKey (PointShape width) ctx.canonicalFreshKey_fresh)
      (scalar.underRetained ctx.canonicalFreshKey (PointShape width) ctx.canonicalFreshKey_fresh)
      (resultRef ctx width))

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime.Input
