/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded
import all QuantumAlg.Components.Encoded.Circuit.Reference
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Native
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # The one sparse seed child on the same complete Window bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse.Seed

noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup
open MeasuredUncompute.Recompute

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) {services : ClassicalOracleModel}

def program := suffixProgram capacity
  (Inversion.Normal.Readout.seedProgram (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin physical.nontrivial)

def native : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  unitaryOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
    ctx.quantumLayout physical.sameWires (program physical)

/-- This fixed child is assigned to the common Chain's single seed field. -/
def code : Circuit (Call.Control.model services) ctx ctx false := .unitary (native physical)

def record (store : Store ctx) : Store ctx × (code (services := services) physical).Path :=
  Hybrid.nativeRecord (services := services) (allowAllocation := false) (native physical) store

lemma code_execute (environment : (Call.Control.model services).Environment) :
    Hybrid.HasRecord (code physical) (record physical)
      (fun _ => (native physical).matrix environment.quantum) environment :=
  Hybrid.native_hasRecord (native physical) environment

lemma record_read (store : Store ctx) {shape : CShape} (input : CInputRef ctx shape) :
    (record (services := services) physical store).1.read input = store.read input := rfl

def blank (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (tail : Address × Extra capacity) : Raw capacity :=
  (Inversion.Normal.Readout.blank capacity input numerator flags, tail)

def seeded (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (tail : Address × Extra capacity) : Raw capacity :=
  (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin input numerator flags, tail)

lemma program_blank (environment : OracleModel.empty.Interpretation)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (tail : Address × Extra capacity) :
    (program physical).applyNormalized environment
        (Call.Phase.Window.ket (blank input numerator flags tail)) =
      Call.Phase.Window.ket (seeded physical input numerator flags tail) := by
  apply UnitaryCircuit.Realizes.onBinaryPrefix_applyNormalized_encoded_ket_of_eq
    (Frame.encoding capacity) (.prod addressEncoding (extraEncoding capacity))
  exact Inversion.Normal.Readout.seedProgram_blank (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin physical.nontrivial environment input numerator flags

def basis (state : Raw capacity) : ctx.register.Index :=
  basisOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
    ctx.quantumLayout physical.sameWires
    ((QubitLayout.canonical _).basisEquiv.symm ((encoding capacity).encode state))

lemma native_blank_reference (environment : OracleModel.empty.Interpretation)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (tail : Address × Extra capacity) {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor ((native physical).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (NormalizedVector.ket (R := ctx.register.prod Reference)
        (basis physical
          (blank input numerator flags tail), reference)).vec =
      (NormalizedVector.ket (R := ctx.register.prod Reference)
        (basis physical
          (seeded physical input numerator flags tail), reference)).vec :=
  UnitaryCircuit.equalWires_reference_ket_of_eq ctx.quantumLayout physical.sameWires
    (program physical) environment (blank input numerator flags tail)
    (seeded physical input numerator flags tail)
    (program_blank physical environment input numerator flags tail) reference

lemma seeded_flags (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (tail : Address × Extra capacity) :
    (seeded physical input numerator flags tail).1.2 = flags :=
  Inversion.Normal.Readout.seeded_flags (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin input numerator flags

lemma seeded_normal_zero (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (normal : flags.2.1 = false) (tail : Address × Extra capacity) :
    (seeded physical input numerator flags tail).1.2.2.1 = false :=
  (congrArg (fun controls : Frame.Controls => controls.2.1)
    (seeded_flags physical input numerator flags tail)).trans normal

lemma seeded_suffix (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (tail : Address × Extra capacity) :
    (seeded physical input numerator flags tail).2 = tail := rfl

lemma code_events (path : (code (services := services) physical).Path) :
    (code physical).eventTrace path = (program physical).eventTrace BitWord.model services := rfl

lemma code_pool (path : (code (services := services) physical).Path) :
    (code physical).resourcePool path = (program physical).eventCost BitWord.model services := by
  rw [Circuit.resourcePool, code_events]
  exact UnitaryCircuit.ofList_eventTrace_eq_eventCost (program physical) BitWord.model services

lemma code_depth (duration : Resource.Event (Call.Control.model services) → Nat)
    (path : (code (services := services) physical).Path) :
    (code physical).depth duration path =
      DepthExpr.depthEval duration ((program physical).eventDepth BitWord.model services) := rfl

lemma code_size : (code (services := services) physical).size = 2 + (program physical).size := by
  have outer := Circuit.circuit_unitary_size (operations := BitWord.model)
    (services := services) (allowAllocation := false) (native physical)
  have inner := unitaryOfEqualWires_size (QubitLayout.canonical (encoding capacity).width).toQuantum
    ctx.quantumLayout physical.sameWires (program physical)
  change (native physical).size = 1 + (program physical).size at inner
  change (code (services := services) physical).size = 1 + (native physical).size at outer
  exact outer.trans ((congrArg (fun count => 1 + count) inner).trans (by omega))

lemma program_quantumTime :
    (program physical).evaluatedEventDepth Resource.Event.quantumDuration ≤ 1 :=
  (suffixProgram_quantumTime capacity _).trans_le
    (Inversion.Normal.Readout.seedProgram_quantumTime_le (Arithmetic.Sparse.modulus params)
      capacity physical.inversionWithin physical.nontrivial)

end
end Point.Window.Query.Sparse.Seed
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
