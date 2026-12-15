/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Prepared.Program
import all QuantumAlg.Components.Classical.Modular.NativePower.Placement

/-! # Actual paid selected-power program support

Only public widths/positions and physical placement construct code. The original
base and full modulus remain actual reads; unit powers and inverse values are
interpretations of the real returned Store, never constructor promises.
-/

namespace QuantumAlg.MAU.Exponentiation.Gidney.Measured.Runtime.Power
noncomputable section
open Execution Execution.Instrument EncodedBit ClassicalRoutines.Modular
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction
attribute [local instance] Classical.decEq
variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {width : Nat}

/-- The original fixed quantum and native-classical execution model. -/
abbrev Model (oracles : OracleModel) (services : ClassicalOracleModel) :=
  ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

/-- One paid native copy loads the actual caller base into the real current word. -/
def loadOp (base : CInputRef ctx (.unsignedWord width))
    (current : CWriteRef ctx (.unsignedWord width)) :
    ClassicalOp (.unsignedWord width) (.unsignedWord width) ctx ctx :=
  .wordUnary .copy width ctx base current

/-- The same real word supplies both operands and the result of alias-safe modular squaring. -/
def square (current : CWriteRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) : Circuit (Model oracles services) ctx
      ctx :=
  NativePower.scopedMultiply (NativePower.wordRead current) (NativePower.wordRead current)
    modulus current

/-- The real copy precedes every public-position square, including the empty iterate. -/
def preparation (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (current : CWriteRef ctx (.unsignedWord width)) (index : Nat) :
    Circuit (Model oracles services) ctx ctx :=
  (BitWord.instruction (execution := Model oracles services) (loadOp base current)).seq
    (.iterate index (square (oracles := oracles) (services := services) current modulus))

/-- The one classical power word retains exactly the original complete quantum bank. -/
lemma scope_wires (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) :
    physical.toQuantum.wires = (Row.weightCtx ctx width).quantumLayout.wires := by
  refine sameWires.trans ?_
  rw [RuntimeCtx.quantumLayout_wires, RuntimeCtx.quantumLayout_wires]
  rfl

/-- Actual power preparation feeds the accepted paid-inverse multiplication on the same bank. -/
def body (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat) :
    Circuit (Model oracles services) (Row.weightCtx ctx (width + 1))
      (Row.weightCtx ctx (width + 1)) :=
  (preparation (oracles := oracles) (services := services) (Row.underWeight base (width + 1))
      (Row.underWeight modulus (width + 1))
    (Row.weightCell ctx (width + 1)) index).seq
    (Prepared.positiveProgram (ctx := Row.weightCtx ctx (width + 1)) layout physical
      (scope_wires physical sameWires) (NativePower.wordRead (Row.weightCell ctx (width + 1)))
      (Row.underWeight modulus (width + 1)))

/-- One actual current-power word is released only after the measured multiplication returns. -/
def positiveProgram (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat) :
    Circuit (Model oracles services) ctx ctx :=
  .workspace (model := Model oracles services) ctx ctx.canonicalFreshKey
    (.unsignedWord (width + 1)) ctx.canonicalFreshKey_fresh
    (body layout physical sameWires base modulus index)


/-- Public capacity zero executes actual identity; all positive capacities pay the full prefix. -/
def program (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (index : Nat) :
    {width : Nat} → MAC.Frame encoding width → CInputRef ctx (.unsignedWord width) →
      CInputRef ctx (.unsignedWord (width + 1)) → Circuit (Model oracles services) ctx ctx
  | 0, _, _, _ => .id (model := Model oracles services) ctx
  | _width + 1, layout, base, modulus =>
      positiveProgram (oracles := oracles) (services := services) layout physical sameWires base
      modulus index

end
end QuantumAlg.MAU.Exponentiation.Gidney.Measured.Runtime.Power
