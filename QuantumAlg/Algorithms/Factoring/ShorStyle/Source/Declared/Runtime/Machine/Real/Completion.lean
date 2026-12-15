/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Observation
import all QuantumAlg.Core.Execution.Basis.Seeded.Allocation
import all QuantumAlg.Core.Execution.Reference.Observation

/-!
# Actual zero-bank completion of the capacity Shor round

Reset uses the same physical bank after measured and verified recovery.
It acts on all actual live bank wires and preserves all store-weighted
reference observations, including the returned verified factor.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape width))
    (parameter : CWriteRef ctx (ParameterShape width))
    (output : CWriteRef ctx (.option (.unsignedWord width)))
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)

include wires in
private lemma reset_qubits (wire : Fin (CapacityObservation.post ctx width).systemCount) :
    ((CapacityObservation.post ctx width).quantumLayout.wire wire).dimension = 2 := by
  let post := CapacityObservation.post ctx width
  have postWires : (CapacityQuery.layout width).wires = post.quantumLayout.wires :=
    wires.trans (ctx.quantumLayout_wires.trans
      ((CapacityObservation.post_quantumWires ctx width).symm.trans post.quantumLayout_wires.symm))
  let positions := positionsOfEqualWires (CapacityQuery.layout width) post.quantumLayout postWires
  obtain ⟨original, rfl⟩ := positions.surjective wire
  exact congrArg QuantumWire.dimension (wireAtCorrespondingPosition
    (CapacityQuery.layout width) post.quantumLayout postWires original)

/-- The real existing reset bank, acting after the actual capacity observation and recovery. -/
def reset : Circuit (CapacityQuery.model width) (CapacityObservation.post ctx width)
    (CapacityObservation.post ctx width) :=
  ZReset.BankParallel.code (oracles := DeclaredSource.model width (2 * width))
    (reset_qubits wires) BitWord.model

/-- One complete actual attempt, including the original paid full-bank reset. -/
def complete : Circuit (CapacityQuery.model width) ctx (CapacityObservation.post ctx width) :=
  .seq (code modulus sample parameter output wires) (reset wires)

variable {environment : (CapacityQuery.model width).Environment}
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))

/-- The complete attempt restores the original owned bank to zero for every input block. -/
lemma complete_seeded :
    BasisSeeded.Holds (CapacityObservation.post ctx width).quantumLayout.zeroLabel
      ((complete modulus sample parameter output wires).execute environment Reference state) :=
  BasisSeeded.seq (environment := environment) (code modulus sample parameter output wires)
    (reset wires) _ state
    (ZReset.BankParallel.seeded (services := .empty) (operations := BitWord.model)
      (oracles := DeclaredSource.model width (2 * width)) (reset_qubits wires)
      ((code modulus sample parameter output wires).execute environment Reference state))

/-- The actual returned verified-factor observation is unchanged by the complete paid reset. -/
lemma complete_reference (weight : Store (CapacityObservation.post ctx width) → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((complete modulus sample parameter output wires).execute environment Reference state)
      (fun record _ => weight record.1) left right =
    ExecutionState.referenceFiberSum
      ((code modulus sample parameter output wires).execute environment Reference state)
      (fun record _ => weight record.1) left right := by
  let actualRound := code modulus sample parameter output wires
  exact (Circuit.referenceFiberSum_execute_seq (environment := environment) actualRound
    (reset wires) state weight left right).trans
      (ZReset.BankParallel.referenceFiberSum_preserved (services := .empty)
        (operations := BitWord.model) (oracles := DeclaredSource.model width (2 * width))
        (reset_qubits wires) (actualRound.execute environment Reference state) weight left right)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound
