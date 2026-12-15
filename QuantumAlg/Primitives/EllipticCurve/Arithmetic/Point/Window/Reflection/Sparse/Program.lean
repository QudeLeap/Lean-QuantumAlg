/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Reflection.Sparse.Fast.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Reflection.PlacedProgram
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Seed
import all QuantumAlg.Components.Encoded.Circuit.Reference

/-!
# The actual sparse reflection child on the same complete paid Window bank

The fixed modulus specializes the pivot, while the original E remains its
quantum control. The complete point frame, address, selector deficit, original
classical Store, hidden state and finite history all remain present. No seed,
preparation, measurement, bank replacement or new execution premise is added.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Reflection.Sparse
noncomputable section

open Execution EncodedBit
open MeasuredUncompute.Recompute

def pivot (params : Arithmetic.Sparse.Parameters) : Fin (2 ^ Arithmetic.Sparse.width params + 1) :=
  ⟨Arithmetic.Sparse.modulus params, by
    have bound := Arithmetic.Sparse.modulus_lt_capacity params
    change Arithmetic.Sparse.modulus params < 2 ^ Arithmetic.Sparse.width params at bound
    omega⟩

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)

def pointProgram := Native.SparseReflection.Physical.program within WordPort.work2
  (Call.Phase.Enable.capacity_pos params within) (pivot params)

/-- The original full point action followed by identity on the actual retained Window suffix. -/
def step (state : Raw capacity) : Raw capacity :=
  (Native.SparseReflection.Physical.step within WordPort.work2
    (Call.Phase.Enable.capacity_pos params within) (pivot params) state.1, state.2)

/-- This actual child does not load a table, reinitialize flags or prepare another bank. -/
def program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (encoding capacity).width).toQuantum :=
  (pointProgram params within).onBinaryPrefix (15 + extraWidth capacity)

lemma program_realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding capacity) (program params within)
      environment (step params within) :=
  (Native.SparseReflection.Physical.realizes within WordPort.work2
    (Call.Phase.Enable.capacity_pos params within) (pivot params) environment).onBinaryPrefix
      (right := .prod addressEncoding (extraEncoding capacity))

lemma program_ket (environment : OracleModel.empty.Interpretation) (state : Raw capacity) :
    (program params within).applyNormalized environment (Call.Phase.Window.ket state) =
      Call.Phase.Window.ket (step params within state) :=
  (program_realizes params within environment).apply_encoded_ket state

lemma retained_suffix (state : Raw capacity) : (step params within state).2 = state.2 := rfl

/-- Inactive E preserves every original binary point/suffix value, including noncanonical X. -/
lemma inactive (state : Raw capacity) (disabled : (Enable.outputBit capacity).get state = false) :
    step params within state = state := by
  apply Prod.ext
  · apply Native.SparseReflection.Physical.inactive
    rw [← Call.Phase.Enable.window_flag capacity
      (Call.Phase.Enable.capacity_pos params within)] at disabled
    exact disabled
  · rfl

variable {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) {services : ClassicalOracleModel}

/-- The original total permutation remains available on arbitrary input words. -/
def originalNative : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  unitaryOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
    ctx.quantumLayout physical.sameWires (program params within)

/-- The measured window uses the faster instruction. Its two work-word premises are
discharged at the actual entry column of the controlled reflection. -/
def native : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  unitaryOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
    ctx.quantumLayout physical.sameWires (fastProgram params within)

def code : Circuit (Call.Control.model services) ctx ctx false :=
  .unitary (native params within physical)

def record (store : Store ctx) : Store ctx ×
    (code params within (services := services) physical).Path :=
  Hybrid.nativeRecord (services := services) (allowAllocation := false)
    (native params within physical) store

/-- All actual Store/Hidden/finite-history blocks follow this same native recorded child. -/
lemma code_execute (environment : (Call.Control.model services).Environment) :
    Hybrid.HasRecord (code params within physical) (record params within physical)
      (fun _ => (native params within physical).matrix environment.quantum) environment :=
  Hybrid.native_hasRecord (native params within physical) environment

lemma record_read (store : Store ctx) {shape : CShape} (input : CInputRef ctx shape) :
    (record params within (services := services) physical store).1.read input = store.read input :=
  rfl

def basis (state : Raw capacity) : ctx.register.Index :=
  basisOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
    ctx.quantumLayout physical.sameWires
    ((QubitLayout.canonical _).basisEquiv.symm ((encoding capacity).encode state))

/-- The original permutation retains exact phase on every word and reference system. -/
lemma native_reference (environment : OracleModel.empty.Interpretation) (state : Raw capacity)
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor ((originalNative params within physical).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (NormalizedVector.ket (R := ctx.register.prod Reference)
        (basis (params := params) physical state, reference)).vec =
      (NormalizedVector.ket (R := ctx.register.prod Reference)
        (basis (params := params) physical (step params within state), reference)).vec :=
  UnitaryCircuit.equalWires_reference_ket_of_eq ctx.quantumLayout physical.sameWires
    (program params within) environment state (step params within state)
    (program_ket params within environment state) reference

end
end Reflection.Sparse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
