/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.SuperdenseCoding.Results
public import QuantumAlg.Algorithms.SuperdenseCoding.Resources
public import QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Algorithms.SuperdenseCoding.Results
import all QuantumAlg.Algorithms.SuperdenseCoding.Specification
import all QuantumAlg.Algorithms.SuperdenseCoding.Construction
import all QuantumAlg.Algorithms.SuperdenseCoding.Resources
import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Resources.Ledger
import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Resources.Events
import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Resources.Space
import all QuantumAlg.Algorithms.SuperdenseCoding.ContextResources
import all QuantumAlg.Algorithms.SuperdenseCoding.Contract.Space
import all QuantumAlg.Core.Base.Accounting.Space
import QuantumAlg.Util.Entrypoint.Bootstrap

/-!
# Actual superdense-coding execution

The complete execution reads the original message storage, applies the
source encoding and decoding, and writes each real Z outcome to its own
result cell. The mathematical support module separately retains the source
communication profile of n shared Bell pairs and n transmitted qubits.
-/

namespace QuantumAlg.SuperdenseCoding
noncomputable section

open _root_.QuantumAlg.SuperdenseCoding.Execution

/-- **Input.** n supplied Bell pairs and the original 2n-bit message in borrowed
classical storage. Only local density and actual stored values restrict admission;
all external-reference extensions are included. The 2n owned result cells may
initially contain arbitrary values.

**Output.** The actual measured bit pairs equal the input message, while the
entire original quantum frame has its source-defined decoded state jointly
with the untouched reference. Every borrowed classical value is restored.

**Resource budget.** At most 3n native one-qubit gates, n CNOTs and 2n Z
measurements and 2n classical bit copies. Reusing the retained measurement
cells gives at most 4n resident classical bits and 2n supplied qubits, including
at most 2n auxiliary classical bits. Quantum computation time is at most four
for a nonempty parallel bank and zero for the empty bank. The static limit is
24n + 17.

**Success.** Probability one for reading the complete message from the actual
measurement cells.

**Source.** Bennett-Wiesner superdense coding [dW19, qcnotes.tex:879-890]. -/
@[expose] public def problem (count : Nat) :
    Problem (.quantum AlgorithmGate.model .empty BitWord.model .empty)
      (context count) (context count) (messageShape count) where
  Witness := SuperdenseMessage count
  valid := fun _ bits => admissible count bits
  initialization := fun _ _ _ => True
  accepts := fun _ bits _ output => output = messageValue bits
  successLB := fun _ _ => ⟨1, le_rfl⟩
  states := fun _ bits => [stateRequirement count bits]
  resources :=
    { events :=
        let m : ExecutionModel := .quantum AlgorithmGate.model .empty BitWord.model .empty
        let one : Resource.Event m → Nat → ResourcePool m := @ResourcePool.singleton m
        let singles := one (.gate AlgorithmGate.Coordinate.singleQubit) 1
        let layer : ResourcePool m :=
          ResourcePool.scale count (one (.classicalOperation (.bit .copy)) 1) +
            ResourcePool.scale count singles
        layer + layer + ResourcePool.scale count
          (one (.gate AlgorithmGate.Coordinate.cnot) 1 + singles) +
          ResourcePool.scale (2 * count) (one (.measurement (2 : ℕ+)) 1)
      resident := SpacePool.ofCounts (kind := .quantum)
        [(.classicalBits, 4 * count), (.quantumSystems 2, 2 * count)]
      auxiliary := SpacePool.ofCounts (kind := .quantum) [(.classicalBits, 2 * count)]
      codeSize := 24 * count + 17 }
  quantumTimeLimit := if count = 0 then 0 else 4

private lemma events_match (count : Nat) : (problem count).resources.events = eventBudget count :=
  rfl

private lemma resident_matches (count : Nat) :
    (problem count).resources.resident = residentBudget count :=
  literal_resident_matches count

private lemma auxiliary_matches (count : Nat) :
    (problem count).resources.auxiliary = auxiliaryBudget count :=
  literal_auxiliary_matches count

/-- One complete actual circuit solves the independent deterministic decoding problem. -/
@[entrypoint]
public theorem main (count : Nat) :
    ∃ candidate : Algorithm (.quantum AlgorithmGate.model .empty BitWord.model .empty)
        (context count) (context count) (messageShape count) false,
      candidate.Solves (problem count) := by
  refine ⟨algorithm count, ?_⟩
  constructor
  · intro environment bits Reference input valid _initialization
    exact superdense_success environment count bits input valid
  · intro environment bits Reference input valid _initialization requirement present
    have same : requirement = stateRequirement count bits := List.mem_singleton.mp present
    subst requirement
    exact superdense_states environment count bits input valid
  · intro environment bits Reference input _valid _initialization
    exact superdense_borrowed environment count input
  · intro _environment _bits _Reference _input _valid _initialization path _supported
    rw [events_match]
    exact superdense_code_events count path
  · intro _environment _bits _Reference _input _valid _initialization path _supported
    rw [resident_matches]
    exact (superdense_code_space count path).1
  · intro _environment _bits _Reference _input _valid _initialization path _supported
    rw [auxiliary_matches]
    exact (superdense_code_space count path).2
  · intro _environment _bits _Reference _input _valid _initialization path _supported
    exact superdense_code_time count path
  · exact (superdense_code_size count).le

end
end QuantumAlg.SuperdenseCoding
