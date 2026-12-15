/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Seed.Frame
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Tables
import all QuantumAlg.Core.Execution.Classical.Workspace.Prefix

/-!
# The five actual lexical table entries after the same resident seed

Only the fixed five workspace indices are exposed. Their keys, storage roles,
references and caller transport are those of the original tail-first allocator.
No retained allocation, circuit, numerical parameter or execution certificate
is stored in these structural descriptions.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables

open Execution EncodedBit ClassicalWorkspace ClassicalRoutines.EllipticCurve

/-- One canonical workspace entry, used at each of the five original scope indices. -/
private abbrev next (ctx : RuntimeCtx .quantum) (shape : CShape) :=
  ctx.addWorkspace ctx.canonicalFreshKey shape ctx.canonicalFreshKey_fresh

/-- One actual fresh head extends the earlier live references without renaming them. -/
private def freshPackage {outer ctx : RuntimeCtx .quantum} {shapes : List CShape}
    {lift : Transport outer ctx} (package : Live lift shapes) (shape : CShape) :
    Live (lift.underWorkspace ctx.canonicalFreshKey shape ctx.canonicalFreshKey_fresh)
      (shape :: shapes) where
  cells :=
    .cons
      { ref := CWriteRef.workspaceHead ctx ctx.canonicalFreshKey shape
          ctx.canonicalFreshKey_fresh
        role := rfl }
      (package.cells.underWorkspace ctx.canonicalFreshKey shape ctx.canonicalFreshKey_fresh)
  distinct := Cells.workspaceCells_cons_distinct _ _
    (Cells.workspaceCells_underWorkspace_avoids_fresh package.cells
      ctx.canonicalFreshKey shape ctx.canonicalFreshKey_fresh)
    (Cells.workspaceCells_underWorkspace_distinct package.cells package.distinct
      ctx.canonicalFreshKey shape ctx.canonicalFreshKey_fresh)
  separated := Cells.workspaceCells_transportSeparated_extend package.cells lift
    ctx.canonicalFreshKey shape ctx.canonicalFreshKey_fresh package.separated

namespace Five

variable (outer : RuntimeCtx .quantum) (width window : Nat)

/-- Each actual table column is one complete unsigned-word array. -/
abbrev shape : CShape := .fixedVector (2 ^ window) (.unsignedWord width)

/-- The original allocator has entered exactly 1 of its five lexical arrays. -/
abbrev context1 := next (outer) (shape width window)

/-- The original allocator has entered exactly 2 of its five lexical arrays. -/
abbrev context2 := next (context1 outer width window) (shape width window)

/-- The original allocator has entered exactly 3 of its five lexical arrays. -/
abbrev context3 := next (context2 outer width window) (shape width window)

/-- The original allocator has entered exactly 4 of its five lexical arrays. -/
abbrev context4 := next (context3 outer width window) (shape width window)

/-- The original allocator has entered exactly 5 of its five lexical arrays. -/
abbrev context5 := next (context4 outer width window) (shape width window)

/-- The empty package precedes the first real workspace push. -/
private def emptyPackage : Live (Transport.id outer) [] :=
  ⟨.nil, by trivial, by trivial⟩

/-- Caller references under the first 1 actual workspace entries. -/
def transport1 : Transport outer (context1 outer width window) :=
  (Transport.id outer).underWorkspace (outer).canonicalFreshKey
    (shape width window) (outer).canonicalFreshKey_fresh

/-- The fresh array package after the original first workspace push. -/
def package1 : Live (transport1 outer width window)
    (List.replicate 1 (shape width window)) :=
  freshPackage (emptyPackage outer) (shape width window)

/-- Caller references under the first 2 actual workspace entries. -/
def transport2 : Transport outer (context2 outer width window) :=
  (transport1 outer width window).underWorkspace (context1 outer width window).canonicalFreshKey
    (shape width window) (context1 outer width window).canonicalFreshKey_fresh

/-- The fresh array package after the original second workspace push. -/
def package2 : Live (transport2 outer width window)
    (List.replicate 2 (shape width window)) :=
  freshPackage (package1 outer width window) (shape width window)

/-- Caller references under the first 3 actual workspace entries. -/
def transport3 : Transport outer (context3 outer width window) :=
  (transport2 outer width window).underWorkspace (context2 outer width window).canonicalFreshKey
    (shape width window) (context2 outer width window).canonicalFreshKey_fresh

/-- The fresh array package after the original third workspace push. -/
def package3 : Live (transport3 outer width window)
    (List.replicate 3 (shape width window)) :=
  freshPackage (package2 outer width window) (shape width window)

/-- Caller references under the first 4 actual workspace entries. -/
def transport4 : Transport outer (context4 outer width window) :=
  (transport3 outer width window).underWorkspace (context3 outer width window).canonicalFreshKey
    (shape width window) (context3 outer width window).canonicalFreshKey_fresh

/-- The fresh array package after the original fourth workspace push. -/
def package4 : Live (transport4 outer width window)
    (List.replicate 4 (shape width window)) :=
  freshPackage (package3 outer width window) (shape width window)

/-- Caller references under the first 5 actual workspace entries. -/
def transport5 : Transport outer (context5 outer width window) :=
  (transport4 outer width window).underWorkspace (context4 outer width window).canonicalFreshKey
    (shape width window) (context4 outer width window).canonicalFreshKey_fresh

/-- The fresh array package after the original fifth workspace push. -/
def package5 : Live (transport5 outer width window)
    (List.replicate 5 (shape width window)) :=
  freshPackage (package4 outer width window) (shape width window)

/-- All five physical array slots preserve the original complete quantum wire order. -/
lemma wires : outer.quantumLayout.wires = (context5 outer width window).quantumLayout.wires := rfl

/-- The exact five workspace entries precede the original complete context. -/
def entryPrefix : WorkspacePrefix outer (context5 outer width window) :=
  (((((WorkspacePrefix.refl outer).underWorkspace outer.canonicalFreshKey
      (shape width window) outer.canonicalFreshKey_fresh).underWorkspace
      (context1 outer width window).canonicalFreshKey (shape width window)
      (context1 outer width window).canonicalFreshKey_fresh).underWorkspace
      (context2 outer width window).canonicalFreshKey (shape width window)
      (context2 outer width window).canonicalFreshKey_fresh).underWorkspace
      (context3 outer width window).canonicalFreshKey (shape width window)
      (context3 outer width window).canonicalFreshKey_fresh).underWorkspace
      (context4 outer width window).canonicalFreshKey (shape width window)
      (context4 outer width window).canonicalFreshKey_fresh

end Five

variable (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
  (empty : base.quantumWires = [])

/-- The same retained G5 cells acquire only the existing modulus scratch entry. -/
def scratchTransport : Transport (context base w capacity baseCount empty)
    (Seed.scratchCtx base w capacity baseCount empty) :=
  (Transport.id _).underWorkspace (Seed.scratchKey base w capacity baseCount empty) .bit
    (context base w capacity baseCount empty).canonicalFreshKey_fresh

/-- The original ten cells supply every per-window table input inside that scratch. -/
def scratchFrame : WindowTables.Outer.Frame (Seed.scratchCtx base w capacity baseCount empty)
    w (2 * (baseCount + 1)) :=
  (tableFrame base w capacity baseCount empty).transport
    (scratchTransport base w capacity baseCount empty)

/-- The deepest context of the five actual per-window array workspaces. -/
abbrev arrayContext (window : Nat) :=
  Five.context5 (Seed.scratchCtx base w capacity baseCount empty) w window

/-- The actual five-array builder uses the same selected row of the original retained frame. -/
def arrayFrame (window : Nat) (row : Fin (2 * (baseCount + 1))) :
    WindowTables.TableFrame (arrayContext base w capacity baseCount empty window) w (2 ^ window) :=
  (scratchFrame base w capacity baseCount empty).tableFrame
    (Five.transport5 (Seed.scratchCtx base w capacity baseCount empty) w window)
    (Five.package5 (Seed.scratchCtx base w capacity baseCount empty) w window).cells
    (Five.package5 (Seed.scratchCtx base w capacity baseCount empty) w window).distinct
    (Five.package5 (Seed.scratchCtx base w capacity baseCount empty) w window).separated row

/-- The same complete runtime bank remains behind the actual five classical arrays. -/
lemma array_wires (window : Nat) :
    (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wires =
      (arrayContext base w capacity baseCount empty window).quantumLayout.wires :=
  (Seed.scratch_wires base w capacity baseCount empty).trans
    (Five.wires (Seed.scratchCtx base w capacity baseCount empty) w window)

end Factory.Prepared.Tables
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
