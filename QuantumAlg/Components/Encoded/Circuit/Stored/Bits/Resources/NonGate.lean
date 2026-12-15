/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits
import all QuantumAlg.Components.GateModel.Algorithm.Resources.NonGate
import all QuantumAlg.Core.Base.Accounting.ResourcePool

/-! # A finite event allowance for the two XOR clears and each actual mask copy -/

namespace QuantumAlg.EncodedBit.StoredBits

open Execution
open AlgorithmGate (NonGateBound)

noncomputable section

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {n : Nat}
  {allocate : Bool}
  (native : Fin n → UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
  (input : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)

private def copyPool (services : ClassicalOracleModel) : ResourcePool (model services) :=
  ResourcePool.singleton (.classicalOperation (.bit .copy))

private def clearPool (services : ClassicalOracleModel) : ResourcePool (model services) :=
  ResourcePool.singleton (.classicalOperation (.bit .xor))

/-- One bit selection is driven by one fresh classical copy, on both branches. -/
private lemma bit_bound (index : Fin n) :
    NonGateBound (bitCode (services := services) native input scratch index allocate)
      (copyPool services) := by
  unfold bitCode
  refine NonGateBound.before_zero (NonGateBound.of_pool (fun _ => le_rfl)) ?_
  intro event valid path
  cases path with
  | inl yes => exact NonGateBound.pure (native index) event valid yes
  | inr no =>
    exact NonGateBound.pure (UnitaryCircuit.identity AlgorithmGate.model .empty ctx.quantumLayout)
      event valid no

private lemma load_bound (positions : List (Fin n)) :
    NonGateBound (loadCode (services := services) native input scratch positions allocate)
      (ResourcePool.scale positions.length (copyPool services)) := by
  induction positions with
  | nil =>
    rw [List.length_nil, ResourcePool.scale, zero_smul]
    exact NonGateBound.pure _
  | cons index rest ih =>
    rw [List.length_cons, ResourcePool.scale, succ_nsmul, add_comm]
    exact (bit_bound native input scratch index).seq ih

/-- Width controls the number of copies. Even the empty word pays both boundary clears. -/
def maskReadEnvelope (services : ClassicalOracleModel) (width : Nat) :
    ResourcePool (model services) :=
  clearPool services + (ResourcePool.scale width (copyPool services) + clearPool services)

lemma code_nonGateBound :
    NonGateBound (code (services := services) native input scratch allocate)
      (maskReadEnvelope services n) := by
  have reads := load_bound (services := services) (allocate := allocate)
    native input scratch (List.finRange n)
  rw [List.length_finRange] at reads
  unfold code maskReadEnvelope
  exact NonGateBound.seq (NonGateBound.of_pool (fun _ => le_rfl))
    (reads.seq (NonGateBound.of_pool (fun _ => le_rfl)))

end

end QuantumAlg.EncodedBit.StoredBits
