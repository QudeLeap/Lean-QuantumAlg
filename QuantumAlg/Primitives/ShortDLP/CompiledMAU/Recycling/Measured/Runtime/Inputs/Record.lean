/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Program
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Prepared.Record
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.One.Record
import all QuantumAlg.Core.Execution.Classical.Workspace.Record

/-! # True canonical-reduction and inverse records inside three real lexical scopes -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs
noncomputable section
open Execution ClassicalRoutines.Modular ClassicalRoutines.NumberTheory.Checked
open MAU.Addition.Gidney.Measured.Runtime.Reduction
open MAU.Multiplication.Gidney.Measured.Runtime
attribute [local instance] Classical.decEq
variable {ctx : RuntimeCtx .quantum} {width : Nat}

def entered (store : Store ctx) : Store (Ctx ctx width) :=
  Prepared.entered (Row.entered store width) width

def reduced (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store (Ctx ctx width)) :=
  Reduce.Native.reduceWordStep (model := Model) (input base) (input modulus) (canonical (ctx
    := ctx) (width := width)) store

def record (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (before : Store (Ctx ctx width) × Model.HiddenState) :
    (Store (Ctx ctx width) × Model.HiddenState) × (body base modulus).Path :=
  let first := reduced base modulus before.1
  let last := Native.Shared.One.record (model := Model) (ctx := Ctx ctx width) (width :=
    width) (canonicalRead (ctx := ctx) (width := width)) (input
    modulus) (status (ctx := ctx) (width := width)) (inverse (ctx := ctx) (width := width))
    environment
    (first.1, before.2)
  (last.1, (first.2, last.2))

def statusCode (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    Circuit Model (InvCtx ctx width) (InvCtx ctx width) :=
  .workspace (model := Model) (InvCtx ctx width) (InvCtx ctx width).canonicalFreshKey .bit
    (InvCtx ctx width).canonicalFreshKey_fresh (body base modulus)

def statusRecord (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment) :=
  Circuit.workspaceRecord (model := Model) (ctx := InvCtx ctx width)
    (InvCtx ctx width).canonicalFreshKey .bit (InvCtx ctx width).canonicalFreshKey_fresh
    (body base modulus) (record base modulus environment)

def inverseCode (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    Circuit Model (WordCtx ctx width) (WordCtx ctx width) :=
  .workspace (model := Model) (WordCtx ctx width) (WordCtx ctx width).canonicalFreshKey
    (.unsignedWord width)
    (WordCtx ctx width).canonicalFreshKey_fresh (statusCode base modulus)

def inverseRecord (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment) :=
  Circuit.workspaceRecord (model := Model) (ctx := WordCtx ctx width)
    (WordCtx ctx width).canonicalFreshKey (.unsignedWord width) (WordCtx ctx
      width).canonicalFreshKey_fresh
    (statusCode base modulus) (statusRecord base modulus environment)

def scopedProgram (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    Circuit Model (ctx) (ctx) :=
  .workspace (model := Model) (ctx) (ctx).canonicalFreshKey (.unsignedWord width)
    (ctx).canonicalFreshKey_fresh (inverseCode base modulus)

def programRecord (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment) :=
  Circuit.workspaceRecord (model := Model) (ctx := ctx)
    (ctx).canonicalFreshKey (.unsignedWord width) (ctx).canonicalFreshKey_fresh
    (inverseCode base modulus) (inverseRecord base modulus environment)

end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs
