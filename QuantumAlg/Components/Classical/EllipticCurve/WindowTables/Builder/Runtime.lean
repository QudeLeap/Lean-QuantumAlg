/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Batch.Runtime
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Circuit
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Rows.Instructions
import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Execution.Trace

/-!
# Five-array construction from the original runtime references

The field specification is absent from the constructor. Every actual row,
coefficient computation, loop and identity clear is retained. Definitional
correspondence preserves both the execution and all original native charges;
it does not replace the paid construction by precomputed table values.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

open Execution Modular.NativePower ClassicalAlgorithms.Modular

namespace TableFrame

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width length : Nat} (frame : TableFrame ctx width length)

/-- The original fifteen doubling slots consume the real stored modulus. -/
def runtimeDoubleRow (source destination : Fin length) : Circuit model ctx ctx :=
  Circuit.forRange 15 fun index =>
    (frame.doubleInstructions source destination index).runtimeCircuit frame.modulus

/-- The unchanged doubling word is definitionally the same fifteen actual instructions. -/
lemma doubleRow_eq_runtimeDoubleRow (spec : ModulusSpec width) (source destination : Fin length) :
    frame.doubleRow (model := model) spec source destination =
      frame.runtimeDoubleRow source destination := rfl

variable {window : Nat} (table : TableFrame ctx width (2 ^ window))

/-- The first seed copies actual inputs; later seeds execute the original paid doubling. -/
def runtimePrepareSeed (level : Fin window) : Circuit model ctx ctx :=
  if level.val = 0 then table.seedRow (layerSeed window level) else
    table.runtimeDoubleRow (previousSeed window level) (layerSeed window level)

/-- One real binary layer retains its complete batch inverse and row writes. -/
def runtimeLayerCircuit (level : Fin window) : Circuit model ctx ctx :=
  let count := layerCount level
  have fits : count < 2 ^ window := by
    have seed := (layerSeed window level).isLt
    have positive := Nat.two_pow_pos level.val
    dsimp only [layerSeed] at seed
    dsimp only [count, layerCount]
    omega
  .seq (table.runtimePrepareSeed level)
    (.seq (Circuit.forRange count fun index =>
        table.denominatorRow (layerSeed window level) (oldRow level index))
      (.seq (table.batch.runtimeCircuit count fits)
        (Circuit.forRange count fun index =>
          table.extendRow (layerSeed window level) (oldRow level index) (newRow level index))))

/-- The complete five-array constructor uses no numerical or field-specification input. -/
def runtimeCircuit : Circuit model ctx ctx :=
  let count := 2 ^ window - 1
  have fits : count < 2 ^ window := by have := Nat.two_pow_pos window; omega
  .seq (Circuit.forRange window table.runtimeLayerCircuit)
    (.seq (Circuit.forRange count fun index =>
        table.tangentDenominatorRow (nonzeroRow window index))
      (.seq (table.batch.runtimeCircuit count fits)
        (.seq (Circuit.forRange count fun index => table.finishRow (nonzeroRow window index))
          (table.clearIdentityRow ⟨0, Nat.two_pow_pos window⟩))))

/-- Removing phantom field arguments leaves the entire original builder unchanged. -/
lemma tableCircuit_eq_runtimeCircuit (spec : ModulusSpec width) :
    table.circuit (model := model) spec = table.runtimeCircuit := rfl

/-- Every native event remains on the same actual complete path. -/
lemma runtimeCircuit_eventTrace (spec : ModulusSpec width)
    (path : (table.runtimeCircuit (model := model)).Path) :
    (table.runtimeCircuit (model := model)).eventTrace path =
      (table.circuit (model := model) spec).eventTrace path := rfl

/-- The same execution retains every original resource coordinate and multiplicity. -/
lemma runtimeCircuit_resourcePool (spec : ModulusSpec width)
    (path : (table.runtimeCircuit (model := model)).Path) :
    (table.runtimeCircuit (model := model)).resourcePool path =
      (table.circuit (model := model) spec).resourcePool path := rfl

/-- Any duration assignment sees exactly the original chronological depth. -/
lemma runtimeCircuit_depth (spec : ModulusSpec width) (duration : Resource.Event model → Nat)
    (path : (table.runtimeCircuit (model := model)).Path) :
    (table.runtimeCircuit (model := model)).depth duration path =
      (table.circuit (model := model) spec).depth duration path := rfl

/-- All stored loops and branches retain their original complete syntax size. -/
lemma runtimeCircuit_size (spec : ModulusSpec width) :
    (table.runtimeCircuit (model := model)).size = (table.circuit (model := model) spec).size := rfl

end TableFrame

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables
