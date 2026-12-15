/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Chain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Query
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Call
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared

/-! # The original six-query sparse Point preserves every protected caller read -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalRoutines.EllipticCurve

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : Nat.le (Nat.add highRemaining lowWidth) 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {shape : CShape} (read : CInputRef ctx shape)

private structure SparseQueryReadFree (source : Inputs capacity ctx) : Prop where
  output : ∀ index, (source.output index).key ∉ read.storageKeys
  mask : source.mask.key ∉ read.storageKeys
  parity : ∀ index, (source.parity index).key ∉ read.storageKeys
  temporary : source.temporary.key ∉ read.storageKeys

private structure SparseCallReadFree (physical : Call.Sparse.Parameters params capacity ctx) :
    Prop where
  output : ∀ index, (physical.results.output index).key ∉ read.storageKeys
  mask : physical.results.mask.key ∉ read.storageKeys
  scratch : physical.scratch.key ∉ read.storageKeys

private structure CommonChainReadFree : Prop where
  query : SparseQueryReadFree read data.source
  call : SparseCallReadFree read data.physical

attribute [local irreducible] CircuitReadSupport

private lemma chain_reads_with_reflection
    {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)
    (valid : shape.Value → Prop) (free : CommonChainReadFree data read)
    (reflect : Circuit (Call.Control.model services) ctx ctx false)
    (stable : CircuitReadSupport environment read valid reflect) :
    CircuitReadSupport environment read valid
      { data.commonChainChildren (services := services) with reflect := reflect }.circuit := by
  let children := { data.commonChainChildren (services := services) with reflect := reflect }
  let native := circuit_unitary_read_support (allowAllocation := false) environment read valid
  let compose := circuit_seq_read_support (allowAllocation := false) environment read valid
  have query (index : Fin 6) : CircuitReadSupport environment read valid
      (children.query index) := by
    exact sparse_query_preserves_reads data.physical.within data.source index environment
      read valid free.query.output free.query.mask free.query.parity free.query.temporary
  have call (kind : Call.Kind) : CircuitReadSupport environment read valid
      (data.physical.code kind) := by
    exact sparse_arithmetic_preserves_reads data.physical kind environment read valid
      free.call.output free.call.mask free.call.scratch (actual_scratch_mask_free data.physical)
  have seed : CircuitReadSupport environment read valid children.seed :=
    compose _ _ (native (Seed.native data.physical)) (native _)
  exact chain_children_preserve_reads environment read valid children seed (native _) query
    (native _) (native _) (call .division) (call .multiplication) (native _) (native _)
    (native _) stable

private lemma actual_common_chain_read_support
    {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)
    (valid : shape.Value → Prop) (free : CommonChainReadFree data read) :
    CircuitReadSupport environment read valid (data.commonChainCode (services := services)) :=
  chain_reads_with_reflection data read environment valid free
    (data.commonChainChildren (services := services)).reflect
    (circuit_unitary_read_support (allowAllocation := false) environment read valid _)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
