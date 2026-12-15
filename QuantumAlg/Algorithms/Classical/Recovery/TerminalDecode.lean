/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Classical.Recovery.TerminalDecode.Runtime.Specification
public import QuantumAlg.Algorithms.Classical.Recovery.TerminalDecode.FixedOrder
import all QuantumAlg.Algorithms.Classical.Recovery.TerminalDecode.Runtime.Program
import all QuantumAlg.Algorithms.Classical.Recovery.TerminalDecode.Runtime.Specification
import all QuantumAlg.Algorithms.Classical.Recovery.TerminalDecode.Runtime.Resources
import all QuantumAlg.Core.Algorithm.Borrowed
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Core.Execution.Circuit.Restoration
import all QuantumAlg.Core.Execution.Trace

/-! # Runtime terminal decoding with a borrowed source-order flag -/

namespace QuantumAlg.ClassicalEndpoints.Recovery.TerminalDecode

noncomputable section

/-- Decode a bit string in the order supplied at runtime.

**Input.**
- A borrowed $w$-bit string and an order bit. True selects big endian and false
  selects little endian. Width zero is allowed.
**Output.**
- The unsigned $w$-bit value of the string in that order. The original string
  and flag retain their joint state with any external reference.
**Resource budget.**
- Either branch uses at most $w$ left shifts and $w$ conditional increments.
  The resident and auxiliary bounds are $2w+1$ and $w$ classical bits.
- Both branches fit in $12w+5$ stored circuit nodes. No quantum systems or
  quantum time are required.
**Success.**
- The decoded value is exact with probability one.
**Source.**
- [dW19, qcnotes.tex:8125] gives the binary value convention. The operation,
  storage and circuit size bounds follow from the two decoding branches.
-/
@[expose] public def problem (width : Nat) :
    Problem (.classical BitWord.model .empty) (Standard.pre (RuntimeInput width))
      (RuntimePost width) (.unsignedWord width) where
  Witness := Unit
  valid := fun _ _ _ => True
  initialization := fun _ _ _ => True
  accepts := fun _ _ => Runtime.acceptsInput width
  successLB := fun _ _ => ⟨1, le_rfl⟩
  states := fun _ _ => []
  resources :=
    { events := ResourcePool.scale width
        (ResourcePool.singleton (model := .classical BitWord.model .empty)
          (.classicalOperation (.wordUnary .shiftLeft width)) +
          ResourcePool.singleton (model := .classical BitWord.model .empty)
            (.classicalOperation (.wordUnary .increment width)))
      resident := SpacePool.ofCounts [(.classicalBits, 2 * width + 1)]
      auxiliary := SpacePool.ofCounts [(.classicalBits, width)]
      codeSize := 12 * width + 5 }
  quantumTimeLimit := 0

/-- The actual fixed decoder meets the stored-order contract for every width. -/
@[entrypoint] public theorem main (width : Nat) :
    ∃ candidate, Algorithm.Solves (allowAllocation := true) candidate (problem width) := by
  refine ⟨uniformAlgorithm width, ?_⟩
  constructor
  · intro environment _witness Reference input _valid _initialization
    exact Runtime.success width environment input
  · intro _environment _witness _Reference _input _valid _initialization _requirement impossible
    cases impossible
  · intro environment _witness Reference input _valid _initialization
    apply AlgorithmRun.restoresBorrowed_of_circuit
    intro reference history _ state
    exact Circuit.borrowedRestored_of_noBorrowedQuantum
      (Runtime.code width) environment (by rfl) reference state
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    exact Runtime.events_le width path
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    exact Runtime.resident_le width path
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    exact Runtime.auxiliary_le width path
  · intro _environment _witness _Reference _input _valid _initialization _path _supported
    exact le_of_eq (Circuit.quantumTime_classicalModel _ _)
  · exact le_of_eq (Runtime.stored_size width)

end

end QuantumAlg.ClassicalEndpoints.Recovery.TerminalDecode
