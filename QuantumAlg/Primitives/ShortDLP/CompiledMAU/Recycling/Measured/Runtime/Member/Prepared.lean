/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Reference.Admission
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.ReferenceKernel
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Arithmetic

/-!
# Original ShortDLP law from the actual paid seed and measured member

Each supported caller block supplies its own input cells and keeps its full
reference through allocation, the paid identity seed, both measured streams,
and the paid inverse. The chronological output is the original Fourier law.
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

noncomputable section

open Execution
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured

attribute [local instance] Classical.decEq
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The source domain states only the actual caller's three input reads. -/
def CallerInput (caller : RuntimeCtx .quantum) (physicalWidth : Nat)
    (generator target : CInputRef caller (.unsignedWord physicalWidth))
    (modulus : CInputRef caller (.unsignedWord (physicalWidth + 1)))
    {wordWidth : Nat} (sourceModulus : BitVec wordWidth)
    (unit targetUnit : (ZMod sourceModulus.toNat)ˣ) (store : Store caller) : Prop :=
  (store.read modulus).toNat = sourceModulus.toNat ∧
    (store.read generator).toNat = (unit : ZMod sourceModulus.toNat).val ∧
    (store.read target).toNat = (targetUnit : ZMod sourceModulus.toNat).val

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)
  (generator target : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)
  {wordWidth : Nat} (sourceModulus : BitVec wordWidth) [NeZero sourceModulus.toNat]

/-- Paid initialization and both actual streams implement the original Store-weighted law. -/
lemma actual_prepared_reference_kernel (positive : 0 < sourceModulus.toNat)
    (fitted : sourceModulus.toNat ≤ 2 ^ (width + 1))
    (generatorAt targetAt : Store caller → (ZMod sourceModulus.toNat)ˣ) {Reference : Register}
    {History : Type} [Fintype History]
    (state : State caller Reference (model.HiddenState × History))
    (legal : ∀ entry, 0 < (state.block entry).mass →
      CallerInput caller (width + 1) generator target modulus sourceModulus
        (generatorAt entry.1) (targetAt entry.1) entry.1)
    (weight : Store (context caller noQuantum m ell (width + 1)) → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
        (((Preparation.runtimePrepare caller noQuantum m ell (width + 1) modulus).seq
          (program caller noQuantum m ell (width + 1) generator target modulus)).execute
            environment Reference state)
        (fun entry _ => weight entry.1) left right =
      ExecutionState.referenceFiberSum state (fun entry _ =>
        memberStoreWeight caller noQuantum m ell width sourceModulus (generatorAt entry.1)
          (targetAt entry.1) weight
          (PreparationObservation.preparedStore caller noQuantum m ell (width + 1) entry.1))
        left right := by
  let first := Preparation.runtimePrepare caller noQuantum m ell (width + 1) modulus
  let second := program caller noQuantum m ell (width + 1) generator target modulus
  let prepared := first.execute environment Reference state
  let bank := context caller noQuantum m ell (width + 1)
  let parent := parentStore caller noQuantum m ell (width + 1)
  let liftedGenerator (store : Store bank) := generatorAt (parent store)
  let liftedTarget (store : Store bank) := targetAt (parent store)
  let allowed (store : Store bank) :=
    MemberInput caller noQuantum m ell width generator target modulus sourceModulus
      (liftedGenerator store) (liftedTarget store) store
  have alignment (store : Store caller) :
      allowed (PreparationObservation.preparedStore caller noQuantum m ell (width + 1) store) ↔
        CallerInput caller (width + 1) generator target modulus sourceModulus
          (generatorAt store) (targetAt store) store := by
    simp only [allowed, MemberInput, CallerInput, Stream.input,
      PreparationObservation.preparedStore_read_input, liftedGenerator, liftedTarget, parent,
      PreparationObservation.preparedStore_parentStore]
  have prepared_legal : ∀ entry, 0 < (prepared.block entry).mass → allowed entry.1 := by
    apply ExecutionState.supported_of_reference_zero prepared (fun entry => allowed entry.1)
    intro leftRef rightRef
    have carried := Preparation.runtimePrepare_reference_store caller noQuantum m ell (width + 1)
      modulus environment Reference state (fun store => if allowed store then 0 else 1)
      leftRef rightRef
    refine carried.trans ?_
    exact ExecutionState.referenceFiberSum_bad_eq_zero state
      (fun entry => allowed
        (PreparationObservation.preparedStore caller noQuantum m ell (width + 1) entry.1))
      (fun entry active => (alignment entry.1).mpr (legal entry active)) leftRef rightRef
  have seeded := (Preparation.runtimePrepare_seed caller noQuantum m ell (width + 1)
    sourceModulus.toNat positive fitted modulus environment Reference state
    (fun entry active => (legal entry active).1)).2.2
  have seq := Circuit.referenceFiberSum_execute_seq first second environment state weight left right
  have measured := actual_seeded_reference_kernel caller noQuantum m ell width generator target
    modulus environment sourceModulus positive fitted liftedGenerator liftedTarget prepared seeded
    prepared_legal weight left right
  have transported := Preparation.runtimePrepare_reference_store caller noQuantum m ell
    (width + 1) modulus environment Reference state
    (fun store => memberStoreWeight caller noQuantum m ell width sourceModulus
      (liftedGenerator store) (liftedTarget store) weight store) left right
  exact seq.trans (measured.trans (by
    simpa only [liftedGenerator, liftedTarget, parent,
      PreparationObservation.preparedStore_parentStore] using transported))

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
