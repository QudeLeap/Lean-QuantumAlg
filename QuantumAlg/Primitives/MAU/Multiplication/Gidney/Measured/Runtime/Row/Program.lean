/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Program
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Layout.Reduction
import all QuantumAlg.Components.Classical.Modular.NativePower.Placement
import all QuantumAlg.Components.Classical.ConstantWord.Circuit

/-!
# Actual stored-coefficient modular multiply-accumulate row

The fixed source position determines only a public basis-weight loader. The
coefficient and complete extended modulus are actual structural reads. The
original physical row consumes the paid product from one real fresh word;
both multiplication scratch cells are released before the measured adder.
No instance datum, literal operand or action certificate selects this program.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Row

noncomputable section

open Execution Execution.Instrument ClassicalRoutines ClassicalRoutines.Modular
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- The public basis weight is loaded by actual instructions before the aliased product write. -/
def preparation (selector : Fin width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (weight : CWriteRef ctx (.unsignedWord width)) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx :=
  (ConstantWord.circuit weight (2 ^ selector.val)).seq
    (NativePower.scopedMultiply coefficient (NativePower.wordRead weight) modulus weight)

/-- The selected original source bit controls this same physical reduction row. -/
def frame : {width : Nat} → Measured.Layout encoding width →
    Fin width → Capacity.Frame encoding width
  | 0, _, selector => Fin.elim0 selector
  | _ + 1, layout, selector => layout.reductionLayout selector

/-- The sole outer temporary stores the real row weight and no quantum system. -/
@[reducible] def weightCtx (ctx : RuntimeCtx .quantum) (width : Nat) : RuntimeCtx .quantum :=
  ctx.addWorkspace ctx.canonicalFreshKey (.unsignedWord width) ctx.canonicalFreshKey_fresh

/-- The actual fresh word is both the loaded right operand and final product output. -/
def weightCell (ctx : RuntimeCtx .quantum) (width : Nat) :
    CWriteRef (weightCtx ctx width) (.unsignedWord width) :=
  CWriteRef.workspaceHead ctx ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh

/-- Every caller operand is transported structurally under the real weight allocation. -/
def underWeight {shape : CShape} (input : CInputRef ctx shape) (width : Nat) :
    CInputRef (weightCtx ctx width) shape :=
  input.underWorkspace ctx.canonicalFreshKey (.unsignedWord width) ctx.canonicalFreshKey_fresh

/-- Actual loading, modular multiplication and measured addition share one lexical weight word. -/
def program (layout : Measured.Layout encoding width)
    (selector : Fin width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx :=
  Circuit.workspace (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    ctx ctx.canonicalFreshKey (.unsignedWord width) ctx.canonicalFreshKey_fresh
    ((preparation selector (underWeight coefficient width) (underWeight modulus width)
      (weightCell ctx width)).seq
        (Capacity.program
          (ctx := weightCtx ctx width)
          physical sameWires (frame layout selector) (underWeight modulus width)
          (NativePower.wordRead (weightCell ctx width))))

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Row
