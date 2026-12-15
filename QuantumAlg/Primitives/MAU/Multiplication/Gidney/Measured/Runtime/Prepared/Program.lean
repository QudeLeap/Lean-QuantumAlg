/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Clean.Program
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Program

/-!
# Clean measured multiplication with a paid stored-modulus inverse producer

Two real lexical cells hold the inverse word and gcd status. The existing
stored-modulus checked inverse runs before the complete clean multiplication,
which reads the inverse from that actual destination. No inverse input or
mathematical certificate chooses code. Public width zero remains identity.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Prepared

noncomputable section

open Execution ClassicalRoutines.Modular
open ClassicalRoutines.NumberTheory.Checked
open MAU.Addition.Gidney.Measured.Runtime.Reduction

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {width : Nat}

/-- The original private inverse word is a genuine lexical workspace cell. -/
abbrev inverseCtx (ctx : RuntimeCtx .quantum) (width : Nat) : RuntimeCtx .quantum :=
  Row.weightCtx ctx width

/-- The real status bit remains live beside the inverse word until Clean returns. -/
abbrev preparedCtx (ctx : RuntimeCtx .quantum) (width : Nat) : RuntimeCtx .quantum :=
  (inverseCtx ctx width).addWorkspace (inverseCtx ctx width).canonicalFreshKey .bit
    (inverseCtx ctx width).canonicalFreshKey_fresh

/-- Original coefficient and full-width modulus reads retain their physical identities. -/
def under {shape : CShape} (input : CInputRef ctx shape) (width : Nat) :
    CInputRef (preparedCtx ctx width) shape :=
  (Row.underWeight input width).underWorkspace (inverseCtx ctx width).canonicalFreshKey .bit
    (inverseCtx ctx width).canonicalFreshKey_fresh

/-- The originally allocated inverse word remains the actual producer destination. -/
def inverseCell (ctx : RuntimeCtx .quantum) (width : Nat) :
    CWriteRef (preparedCtx ctx width) (.unsignedWord width) :=
  (Row.weightCell ctx width).underWorkspace (inverseCtx ctx width).canonicalFreshKey .bit
    (inverseCtx ctx width).canonicalFreshKey_fresh

/-- The original gcd-equals-one decision writes this real private status bit. -/
def statusCell (ctx : RuntimeCtx .quantum) (width : Nat) :
    CWriteRef (preparedCtx ctx width) .bit :=
  CWriteRef.workspaceHead (inverseCtx ctx width) (inverseCtx ctx width).canonicalFreshKey .bit
    (inverseCtx ctx width).canonicalFreshKey_fresh

/-- The two classical scopes retain exactly the original quantum wires. -/
lemma prepared_wires (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) :
    physical.toQuantum.wires = (preparedCtx ctx width).quantumLayout.wires := by
  refine sameWires.trans ?_
  rw [RuntimeCtx.quantumLayout_wires, RuntimeCtx.quantumLayout_wires]
  rfl

/-- The unchanged paid inverse producer precedes Clean on its actual destination reference. -/
def positiveBody
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services)
      (preparedCtx ctx (width + 1)) (preparedCtx ctx (width + 1)) :=
  (Native.Shared.withCheckedInverse (model :=
    .quantum AlgorithmGate.model oracles BitWord.model services)
    (under coefficient (width + 1)) (under modulus (width + 1))
    (statusCell ctx (width + 1)) (inverseCell ctx (width + 1))).seq
    (Clean.positiveProgram (ctx := preparedCtx ctx (width + 1))
      layout physical (prepared_wires physical sameWires) (under coefficient (width + 1))
      (Native.decisionRead (inverseCell ctx (width + 1))) (under modulus (width + 1)))

/-- Both private caller fields are released only after the real Clean execution. -/
def positiveProgram
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx :=
  .workspace (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    ctx ctx.canonicalFreshKey (.unsignedWord (width + 1)) ctx.canonicalFreshKey_fresh
    (.workspace (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (inverseCtx ctx (width + 1))
      (inverseCtx ctx (width + 1)).canonicalFreshKey .bit
      (inverseCtx ctx (width + 1)).canonicalFreshKey_fresh
      (positiveBody layout physical sameWires coefficient modulus))

/-- Only public width dispatches; positive widths always pay the original inverse producer. -/
def program (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) :
    {width : Nat} → MAC.Frame encoding width → CInputRef ctx (.unsignedWord width) →
      CInputRef ctx (.unsignedWord (width + 1)) →
      Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx
  | 0, _, _, _ =>
      .id (model := .quantum AlgorithmGate.model oracles BitWord.model services) ctx
  | _width + 1, layout, coefficient, modulus =>
      positiveProgram layout physical sameWires coefficient modulus

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Prepared
