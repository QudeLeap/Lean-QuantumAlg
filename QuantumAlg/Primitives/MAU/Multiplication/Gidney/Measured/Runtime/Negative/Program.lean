/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.MAC.Program

/-!
# Actual negative-coefficient preparation followed by the fixed-capacity MAC

The original extended modulus and coefficient are real reads. Five native
classical instructions materialize the canonical negative coefficient in a
fresh word. The shorter extended scratch is released before the actual MAC;
no measured instrument is inverted or chosen from instance data.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Negative

noncomputable section

open Execution Execution.Instrument ClassicalRoutines.Modular
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- The actual coefficient is widened before either remainder or subtraction. -/
def load (coefficient : CInputRef ctx (.unsignedWord width))
    (scratch : CWriteRef ctx (.unsignedWord (width + 1))) :
    ClassicalOp (.unsignedWord width) (.unsignedWord (width + 1)) ctx ctx :=
  .wordResize width (width + 1) ctx coefficient scratch

/-- The same extended scratch is read before its real remainder write. -/
def reduce (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (scratch : CWriteRef ctx (.unsignedWord (width + 1))) :
    ClassicalOp (.product (.unsignedWord (width + 1)) (.unsignedWord (width + 1)))
      (.unsignedWord (width + 1)) ctx ctx :=
  .wordBinary .remainder (width + 1) ctx (.product (NativePower.wordRead scratch) modulus) scratch

/-- The original actual modulus minus the canonical scratch is computed at extended width. -/
def subtract (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (scratch : CWriteRef ctx (.unsignedWord (width + 1))) :
    ClassicalOp (.product (.unsignedWord (width + 1)) (.unsignedWord (width + 1)))
      (.unsignedWord (width + 1)) ctx ctx :=
  .wordBinary .sub (width + 1) ctx (.product modulus (NativePower.wordRead scratch)) scratch

/-- The canonical negative coefficient is materialized in its real caller output word. -/
def finish (scratch : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) :
    ClassicalOp (.unsignedWord (width + 1)) (.unsignedWord width) ctx ctx :=
  .wordResize (width + 1) width ctx (NativePower.wordRead scratch) output

/-- Five actual native instructions compute the canonical negative coefficient. -/
def body (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (scratch : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx :=
  (BitWord.instruction (execution := .quantum AlgorithmGate.model oracles BitWord.model services)
    (load coefficient scratch)).seq
    ((BitWord.instruction (execution := .quantum AlgorithmGate.model oracles BitWord.model services)
      (reduce modulus scratch)).seq
      ((BitWord.instruction (execution :=
        .quantum AlgorithmGate.model oracles BitWord.model services) (subtract modulus scratch)).seq
        ((BitWord.instruction (execution :=
          .quantum AlgorithmGate.model oracles BitWord.model services) (reduce modulus scratch)).seq
          (BitWord.instruction (execution :=
            .quantum AlgorithmGate.model oracles BitWord.model services) (finish scratch output)))))
/-- The extended arithmetic scratch is released before any quantum MAC row. -/
def prepare (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx :=
  .workspace (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    ctx ctx.canonicalFreshKey (.unsignedWord (width + 1)) ctx.canonicalFreshKey_fresh
    (body (Row.underWeight coefficient (width + 1)) (Row.underWeight modulus (width + 1))
      (Row.weightCell ctx (width + 1))
      (output.underWorkspace ctx.canonicalFreshKey (.unsignedWord (width + 1))
        ctx.canonicalFreshKey_fresh))
/-- A real temporary coefficient feeds the complete accepted forward MAC. -/
def positiveProgram (layout : MAC.Frame encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx :=
  .workspace (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    ctx ctx.canonicalFreshKey (.unsignedWord width) ctx.canonicalFreshKey_fresh
    ((prepare (Row.underWeight coefficient width) (Row.underWeight modulus width)
      (Row.weightCell ctx width)).seq
        (MAC.program (width := width) (ctx := Row.weightCtx ctx width) physical sameWires layout
          (NativePower.wordRead (Row.weightCell ctx width)) (Row.underWeight modulus width)))

/-- Negative multiply-accumulate uses actual preparation at positive capacity and literal zero
id. -/
def program (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) :
    {width : Nat} → MAC.Frame encoding width → CInputRef ctx (.unsignedWord width) →
      CInputRef ctx (.unsignedWord (width + 1)) →
        Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx
  | 0, _, _, _ => .id (model := .quantum AlgorithmGate.model oracles BitWord.model services) ctx
  | width + 1, layout, coefficient, modulus =>
      positiveProgram (width := width + 1) layout physical sameWires coefficient modulus

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Negative
