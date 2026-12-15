/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Execution
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Resources
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Size

/-! # Runtime modular power using the caller's read-only modulus directly -/

namespace QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime.Borrowed

open Execution ClassicalAlgorithms.Modular

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

@[reducible] def baseCtx (ctx : RuntimeCtx kind) (width : Nat) : RuntimeCtx kind :=
  ctx.addWorkspace ctx.canonicalFreshKey (.unsignedWord width) ctx.canonicalFreshKey_fresh

@[reducible] def powerCtx (ctx : RuntimeCtx kind) (width : Nat) : RuntimeCtx kind :=
  (baseCtx ctx width).addWorkspace (baseCtx ctx width).canonicalFreshKey
    (.unsignedWord width) (baseCtx ctx width).canonicalFreshKey_fresh

def underPower {shape : CShape} (input : CInputRef ctx shape) (width : Nat) :
    CInputRef (powerCtx ctx width) shape :=
  (input.underWorkspace ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh).underWorkspace (baseCtx ctx width).canonicalFreshKey
    (.unsignedWord width) (baseCtx ctx width).canonicalFreshKey_fresh

def writeUnderPower {shape : CShape} (output : CWriteRef ctx shape) (width : Nat) :
    CWriteRef (powerCtx ctx width) shape :=
  (output.underWorkspace ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh).underWorkspace (baseCtx ctx width).canonicalFreshKey
    (.unsignedWord width) (baseCtx ctx width).canonicalFreshKey_fresh

def baseCell (ctx : RuntimeCtx kind) (width : Nat) :
    CWriteRef (powerCtx ctx width) (.unsignedWord width) :=
  (CWriteRef.workspaceHead ctx ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh).underWorkspace (baseCtx ctx width).canonicalFreshKey
    (.unsignedWord width) (baseCtx ctx width).canonicalFreshKey_fresh

def accumulatorCell (ctx : RuntimeCtx kind) (width : Nat) :
    CWriteRef (powerCtx ctx width) (.unsignedWord width) :=
  CWriteRef.workspaceHead (baseCtx ctx width) (baseCtx ctx width).canonicalFreshKey
    (.unsignedWord width) (baseCtx ctx width).canonicalFreshKey_fresh

def unpackBaseOp (base : CInputRef ctx (.canonicalResidue width)) :
    ClassicalOp (.canonicalResidue width) (.unsignedWord width)
      (powerCtx ctx width) (powerCtx ctx width) :=
  .unpackCanonicalResidue width (powerCtx ctx width) (underPower base width) (baseCell ctx width)

def initializeOp (ctx : RuntimeCtx kind) (width : Nat) :
    ClassicalOp (.unsignedWord width) (.unsignedWord width)
      (powerCtx ctx width) (powerCtx ctx width) :=
  .wordUnary .increment width (powerCtx ctx width)
    (wordRead (accumulatorCell ctx width)) (accumulatorCell ctx width)

def copyResultOp (output : CWriteRef ctx (.unsignedWord width)) :
    ClassicalOp (.unsignedWord width) (.unsignedWord width)
      (powerCtx ctx width) (powerCtx ctx width) :=
  .wordUnary .copy width (powerCtx ctx width)
    (wordRead (accumulatorCell ctx width)) (writeUnderPower output width)

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {exponentWidth : Nat}

/-- Every exponent iteration reads the original extended modulus under both scratch scopes. -/
def powerBody (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) :
    Circuit model (powerCtx ctx width) (powerCtx ctx width) :=
  .seq (BitWord.instruction (execution := model) (unpackBaseOp base))
    (.seq (BitWord.instruction (execution := model) (initializeOp ctx width))
      (.seq (exponentCircuit (model := model)
        (wordRead (baseCell ctx width)) (underPower exponent width)
        (underPower modulus width) (accumulatorCell ctx width))
        (BitWord.instruction (execution := model) (copyResultOp output))))

/-- Only the raw base and accumulator are allocated at the power boundary. -/
def into (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) : Circuit model ctx ctx :=
  .workspace ctx ctx.canonicalFreshKey (.unsignedWord width) ctx.canonicalFreshKey_fresh
    (.workspace (baseCtx ctx width) (baseCtx ctx width).canonicalFreshKey
      (.unsignedWord width) (baseCtx ctx width).canonicalFreshKey_fresh
      (powerBody (model := model) modulus base exponent output))

/-- An exact syntactic count for the same borrowed-read program. -/
def codeSize (exponentWidth : Nat) : Nat := 18 * exponentWidth + 9

lemma into_size (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) :
    (into (model := model) modulus base exponent output).size = codeSize exponentWidth := by
  simp only [into, powerBody, BitWord.instruction, Circuit.circuit_workspace_size,
    Circuit.circuit_seq_size, Circuit.circuit_classical_size, Runtime.exponentCircuit_size,
    codeSize]
  omega

lemma into_visited (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (into (model := model) modulus base exponent output).Path)
    (visited : RuntimeCtx model.kind)
    (present : visited ∈
      (into (model := model) modulus base exponent output).visitedContexts path) :
    visited ∈ [ctx, baseCtx ctx width, powerCtx ctx width,
      productCtx (powerCtx ctx width) width, divisionCtx (powerCtx ctx width) width] := by
  simp only [into, powerBody, BitWord.instruction, Circuit.visitedContexts,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at present
  rcases present with rfl | rfl | rfl | rfl | powered | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp
  · have inner := nativePower_fold_visited (wordRead (baseCell ctx width))
      (underPower modulus width) (accumulatorCell ctx width)
      (List.ofFn (fun index : Fin exponentWidth =>
        CInputRef.wordBitGet (underPower exponent width) index)) path.2.2.1 visited powered
    exact List.mem_append_right [ctx, baseCtx ctx width] inner
  · simp
  · simp
  · simp

end

end QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime.Borrowed
