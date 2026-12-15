/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation.Observation
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Program
import all QuantumAlg.Core.Execution.Classical.Workspace.Prefix.Embedding
import all QuantumAlg.Core.Execution.Instrument.WorkspacePrefix
import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Components.Encoded.BitGates.GateSpec

/-! # Paid loading of the actual runtime canonical identity seed -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation
noncomputable section
open Execution ClassicalWorkspace
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open MAU.Multiplication.Gidney.Measured.Runtime
private abbrev Model := ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model .empty
attribute [local instance] Classical.decEq

abbrev SeedOneCtx (ctx : RuntimeCtx .quantum) (width : Nat) := Inputs.WordCtx ctx (width + 1)

abbrev SeedCtx (ctx : RuntimeCtx .quantum) (width : Nat) :=
  (SeedOneCtx ctx width).addWorkspace (SeedOneCtx ctx width).canonicalFreshKey .bit
    (SeedOneCtx ctx width).canonicalFreshKey_fresh

def seedPrefix (ctx : RuntimeCtx .quantum) (width : Nat) :
    WorkspacePrefix ctx (SeedCtx ctx width) :=
  ((WorkspacePrefix.refl ctx).underWorkspace ctx.canonicalFreshKey
    (.unsignedWord (width + 1)) ctx.canonicalFreshKey_fresh).underWorkspace
    (SeedOneCtx ctx width).canonicalFreshKey .bit
    (SeedOneCtx ctx width).canonicalFreshKey_fresh

def seedUnder {ctx : RuntimeCtx .quantum} (width : Nat) {shape : CShape}
    (ref : CInputRef ctx shape) : CInputRef (SeedCtx ctx width) shape :=
  (Row.underWeight ref (width + 1)).underWorkspace (SeedOneCtx ctx width).canonicalFreshKey .bit
    (SeedOneCtx ctx width).canonicalFreshKey_fresh

def seedOne (ctx : RuntimeCtx .quantum) (width : Nat) :
    CWriteRef (SeedCtx ctx width) (.unsignedWord (width + 1)) :=
  (Row.weightCell ctx (width + 1)).underWorkspace (SeedOneCtx ctx width).canonicalFreshKey .bit
    (SeedOneCtx ctx width).canonicalFreshKey_fresh

def seedFlag (ctx : RuntimeCtx .quantum) (width : Nat) : CWriteRef (SeedCtx ctx width) .bit :=
  CWriteRef.workspaceHead (SeedOneCtx ctx width) (SeedOneCtx ctx width).canonicalFreshKey .bit
    (SeedOneCtx ctx width).canonicalFreshKey_fresh

def seedIncrement (ctx : RuntimeCtx .quantum) (width : Nat) :
    ClassicalOp (.unsignedWord (width + 1)) (.unsignedWord (width + 1))
      (SeedCtx ctx width) (SeedCtx ctx width) :=
  .wordUnary .increment (width + 1) _ (.storage (seedOne ctx width).toCStorageRef)
    (seedOne ctx width)

def seedEqual {ctx : RuntimeCtx .quantum} (width : Nat)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    ClassicalOp (.product (.unsignedWord (width + 1)) (.unsignedWord (width + 1))) .bit
      (SeedCtx ctx width) (SeedCtx ctx width) :=
  .wordBinary .equal (width + 1) _
    (.product (seedUnder width modulus) (.storage (seedOne ctx width).toCStorageRef))
    (seedFlag ctx width)

def seedClassical {ctx : RuntimeCtx .quantum} (width : Nat)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    Circuit Model (SeedCtx ctx width) (SeedCtx ctx width) :=
  (BitWord.instruction (execution := Model) (seedIncrement ctx width)).seq
    (BitWord.instruction (execution := Model) (seedEqual width modulus))

def seedSource (width : Nat) :
    UnitaryCircuit AlgorithmGate.model .empty (Physical.qubits width).toQuantum :=
  match width with
  | 0 => UnitaryCircuit.identity _ _ _
  | w + 1 => (EncodedBit.GateSpec.x ((Physical.layout (w + 1)).source ⟨0, by omega⟩)).program
      (Physical.qubits (w + 1)) .empty

def seedArm {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (value : CShape.Value .bit) : UnitaryCircuit AlgorithmGate.model .empty
      (SeedCtx ctx width).quantumLayout :=
  if value.toBool then UnitaryCircuit.identity _ _ _ else
    unitaryOfEqualWires (Physical.qubits width).toQuantum (SeedCtx ctx width).quantumLayout
      (sameWires.trans (Instrument.WorkspacePrefix.wires (seedPrefix ctx width)))
      (seedSource width)

def seedSelect {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires) :
    Circuit Model (SeedCtx ctx width) (SeedCtx ctx width) :=
  .ifBit (.storage (seedFlag ctx width).toCStorageRef)
    (.unitary (seedArm width sameWires (.bit true)))
    (.unitary (seedArm width sameWires (.bit false)))

def seedBody {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    Circuit Model (SeedCtx ctx width) (SeedCtx ctx width) :=
  (seedClassical width modulus).seq (seedSelect width sameWires)

def seedScopes {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) : Circuit Model ctx ctx :=
  .workspace (model := Model) ctx ctx.canonicalFreshKey (.unsignedWord (width + 1))
    ctx.canonicalFreshKey_fresh
    (.workspace (model := Model) (SeedOneCtx ctx width)
      (SeedOneCtx ctx width).canonicalFreshKey .bit
      (SeedOneCtx ctx width).canonicalFreshKey_fresh (seedBody width sameWires modulus))

def seedProgram {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) : Circuit Model ctx ctx :=
  match width with
  | 0 => .id (model := Model) ctx
  | w + 1 => seedScopes (w + 1) sameWires modulus

def runtimeAllocate (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
    (m ell width : Nat) : Circuit Model caller (context caller noQuantum m ell width) :=
  (Circuit.prepareZero (gates := AlgorithmGate.model) (oracles := .empty)
    (operations := BitWord.model) (classicalOracles := .empty) caller caller.canonicalFreshKey
    (Physical.qubits width).toQuantum caller.runtimeCtx_canonicalFreshKey_fresh
    (ShortDLP.CompiledMAU.Recycling.Measured.preparationDisjoint caller noQuantum width)).seq
    (MeasurementCells.allocate (model := Model) (bankContext caller noQuantum width) 2
      (resultBits m ell + (width - 2)))

def runtimePrepare (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
    (m ell width : Nat) (modulus : CInputRef caller (.unsignedWord (width + 1))) :
    Circuit Model caller (context caller noQuantum m ell width) :=
  (runtimeAllocate caller noQuantum m ell width).seq
    (seedProgram width (context_wires caller noQuantum m ell width)
      (PreparationObservation.preparedInput caller noQuantum m ell width modulus))

end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation
