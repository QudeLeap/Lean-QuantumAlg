/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Parameters
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.ProductDispatch.Member
import all QuantumAlg.Algorithms.Factoring.RSA.Recycling.ClassicalFrame.Layout
import all QuantumAlg.Core.Execution.Basis.Seeded.Allocation
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Reference.Weighted
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation.Seed
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Reload
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Source.Context

/-! # Original seed and complete reference observations after the actual member suffix -/

namespace QuantumAlg.Factoring.RSA.Measured.ProductDispatch.Member

open Execution EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling (model)
open ShortDLP.CompiledMAU.Recycling.Measured

noncomputable section

variable [configuration : Configuration]
  (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N count : Nat)

private abbrev memberSeed : (bank base noQuantum N count).register.Index :=
  preparedSeed (frame base N count) (frameNoQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) (modulusWord N).toNat

private abbrev measuredAndPacked (input : Input N) (batch : Fin count)
    (index : Fin membersPerBatch) :
    Circuit model (bank base noQuantum N count) (bank base noQuantum N count) :=
  (selected base noQuantum N count input batch).seq (pack base noQuantum N count batch index)

/-- The real final reset establishes the original seed from every incoming mixed state. -/
lemma seeded (input : Input N) (batch : Fin count) (index : Fin membersPerBatch)
    (environment : model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State (bank base noQuantum N count) Reference (model.HiddenState × History)) :
    BasisSeeded.Holds (memberSeed base noQuantum N count)
      ((code base noQuantum N count input batch index).execute environment Reference state) :=
  BasisSeeded.seq (environment := environment)
    (measuredAndPacked base noQuantum N count input batch index)
    (reset base noQuantum N count) (memberSeed base noQuantum N count) state
    (Reload.measuredResetReload_seeded (frame base N count)
      (frameNoQuantum base noQuantum N count) (shortLogBits N) (tradeoffBits N)
      (arithmeticBits N) (modulusWord N).toNat _)

/-- Reset and reload preserve each packed-store observation with its complete reference block. -/
lemma reference_after_pack (input : Input N) (batch : Fin count) (index : Fin membersPerBatch)
    (environment : model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State (bank base noQuantum N count) Reference (model.HiddenState × History))
    (weight : Store (bank base noQuantum N count) → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((code base noQuantum N count input batch index).execute environment Reference state)
      (fun entry _ => weight entry.1) left right =
      ExecutionState.referenceFiberSum
        ((measuredAndPacked base noQuantum N count input batch index).execute
          environment Reference state) (fun entry _ => weight entry.1) left right := by
  let first := measuredAndPacked base noQuantum N count input batch index
  let suffix := reset base noQuantum N count
  change ExecutionState.referenceFiberSum ((first.seq suffix).execute environment Reference state)
    (fun entry _ => weight entry.1) left right = _
  rw [Circuit.execute_seq]
  simp only [State.mapHistory, ExecutionState.referenceFiberSum_mapClassical]
  exact Reload.measuredResetReload_referenceFiberSum (environment := environment)
    (frame base N count) (frameNoQuantum base noQuantum N count) (shortLogBits N)
    (tradeoffBits N) (arithmeticBits N) (modulusWord N).toNat _ weight left right

end

end QuantumAlg.Factoring.RSA.Measured.ProductDispatch.Member
