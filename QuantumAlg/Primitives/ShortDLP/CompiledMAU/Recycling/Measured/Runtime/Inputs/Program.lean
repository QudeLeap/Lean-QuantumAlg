/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Prepared.Program
import all QuantumAlg.Components.Classical.Modular.Reduce.Native
import all QuantumAlg.Core.Execution.Classical.Workspace.Prefix.Embedding

/-! # Actual private canonical reduction and paid inverse preparation -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs
noncomputable section
open Execution ClassicalRoutines.Modular ClassicalRoutines.NumberTheory.Checked
open MAU.Addition.Gidney.Measured.Runtime.Reduction
open MAU.Multiplication.Gidney.Measured.Runtime
attribute [local instance] Classical.decEq
variable {ctx : RuntimeCtx .quantum} {width : Nat}

private abbrev Model := ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model .empty

private abbrev Ctx (ctx : RuntimeCtx .quantum) (width : Nat) :=
  Prepared.preparedCtx (Row.weightCtx ctx width) width

private abbrev WordCtx (ctx : RuntimeCtx .quantum) (width : Nat) := Row.weightCtx ctx width

private abbrev InvCtx (ctx : RuntimeCtx .quantum) (width : Nat) :=
  Prepared.inverseCtx (WordCtx ctx width) width

def input {shape : CShape} (ref : CInputRef ctx shape) : CInputRef (Ctx ctx width) shape :=
  Prepared.under (Row.underWeight ref width) width

def writeUnder (ref : CWriteRef (Row.weightCtx ctx width) (.unsignedWord width)) :
    CWriteRef (Ctx ctx width) (.unsignedWord width) :=
  (ref.underWorkspace (Row.weightCtx ctx width).canonicalFreshKey (.unsignedWord width)
    (Row.weightCtx ctx width).canonicalFreshKey_fresh).underWorkspace
      (Prepared.inverseCtx (Row.weightCtx ctx width) width).canonicalFreshKey .bit
      (Prepared.inverseCtx (Row.weightCtx ctx width) width).canonicalFreshKey_fresh

def canonical : CWriteRef (Ctx ctx width) (.unsignedWord width) :=
  writeUnder (Row.weightCell ctx width)

def canonicalRead : CInputRef (Ctx ctx width) (.unsignedWord width) :=
  Prepared.under (Native.decisionRead (Row.weightCell ctx width)) width

def inverse : CWriteRef (Ctx ctx width) (.unsignedWord width) :=
  Prepared.inverseCell (Row.weightCtx ctx width) width

def status : CWriteRef (Ctx ctx width) .bit :=
  Prepared.statusCell (Row.weightCtx ctx width) width

def body (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) : Circuit Model (Ctx ctx width)
      (Ctx ctx width) :=
  (Reduce.Native.reduceWord (model := Model) (input base) (input modulus) (canonical (ctx :=
    ctx) (width := width))).seq
    (Native.Shared.withCheckedInverse (model := Model) (canonicalRead (ctx := ctx) (width :=
      width)) (input modulus) (status (ctx := ctx) (width := width)) (inverse (ctx := ctx)
      (width := width)))

def program (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) : Circuit Model ctx ctx :=
  .workspace (model := Model) ctx ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh
    (.workspace (model := Model) (Row.weightCtx ctx width) (Row.weightCtx ctx
      width).canonicalFreshKey
      (.unsignedWord width) (Row.weightCtx ctx width).canonicalFreshKey_fresh
      (.workspace (model := Model) (Prepared.inverseCtx (Row.weightCtx ctx width) width)
        (Prepared.inverseCtx (Row.weightCtx ctx width) width).canonicalFreshKey .bit
        (Prepared.inverseCtx (Row.weightCtx ctx width) width).canonicalFreshKey_fresh
        (body base modulus)))

def extension : ClassicalWorkspace.WorkspacePrefix ctx (Ctx ctx width) :=
  (((ClassicalWorkspace.WorkspacePrefix.refl ctx).underWorkspace ctx.canonicalFreshKey
    (.unsignedWord width) ctx.canonicalFreshKey_fresh).underWorkspace
      (WordCtx ctx width).canonicalFreshKey (.unsignedWord width)
      (WordCtx ctx width).canonicalFreshKey_fresh).underWorkspace
        (InvCtx ctx width).canonicalFreshKey .bit (InvCtx ctx width).canonicalFreshKey_fresh

/-- A real private lexical scope keeps all three cells live around its fixed actual continuation. -/
def scope (ctx : RuntimeCtx .quantum) (width : Nat)
    (continuation : Circuit Model (Ctx ctx width) (Ctx ctx width)) : Circuit Model ctx ctx :=
  .workspace (model := Model) ctx ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh
    (.workspace (model := Model) (WordCtx ctx width) (WordCtx ctx width).canonicalFreshKey
      (.unsignedWord width) (WordCtx ctx width).canonicalFreshKey_fresh
      (.workspace (model := Model) (InvCtx ctx width) (InvCtx ctx width).canonicalFreshKey .bit
        (InvCtx ctx width).canonicalFreshKey_fresh continuation))

/-- The standalone producer uses precisely this real enclosing scope. -/
lemma program_scope (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    program base modulus = scope ctx width (body base modulus) := rfl

end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs
