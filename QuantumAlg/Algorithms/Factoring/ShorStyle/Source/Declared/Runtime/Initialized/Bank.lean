/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Persistent
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Initialization.Preparation

/-! # The original persistent allocations and their single prepared bank -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.Initialized

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

include noQuantum in
/-- The actual retained initializer preserves the empty incoming quantum carrier. -/
lemma noQuantumStorage : (Persistent.context base N).quantumWires = [] :=
  (Persistent.quantumWires base N).trans noQuantum

/-- Precisely one actual bank is added after the genuine persistent allocations. -/
def bank : RuntimeCtx .quantum :=
  bankContext (Persistent.context base N) (noQuantumStorage base noQuantum N) N

/-- Quantum preparation preserves each real writable persistent storage identity. -/
def liftWrite {shape : CShape} (cell : CWriteRef (Persistent.context base N) shape) :
    CWriteRef (bank base noQuantum N) shape where
  toCStorageRef := cell.toCStorageRef.underOwnedLayout
    (Persistent.context base N).canonicalFreshKey (layout N)
    (Persistent.context base N).canonicalFreshKey_fresh
    (allocationDisjoint (Persistent.context base N) (noQuantumStorage base noQuantum N) N)
  writable := cell.writable

/-- The actual initializer's four selector cells survive preparation on the same keys. -/
def cells : NativeFactorScan.Cells (bank base noQuantum N) N where
  candidate := liftWrite base noQuantum N (Persistent.candidateRef base N)
  accepted := liftWrite base noQuantum N (Persistent.acceptedRef base N)
  selected := liftWrite base noQuantum N (Persistent.selectedRef base N)
  scratch := liftWrite base noQuantum N (Persistent.scratchRef base N)

/-- The real optional result remains the only destination for final paid packing. -/
def result : CWriteRef (bank base noQuantum N) (.option (.unsignedWord (modulusBits N))) :=
  liftWrite base noQuantum N (Persistent.resultRef base N)

/-- The producer's actual bank has exactly the declared member's physical wire list. -/
lemma bank_wires : (bank base noQuantum N).quantumWires = (layout N).wires :=
  bankContext_wires (Persistent.context base N) (noQuantumStorage base noQuantum N) N

variable {environment : (executionModel N).Environment}

/-- Genuine retained allocation and Boolean clearing precede the one real zero preparation. -/
def ready : Circuit (executionModel N) base (bank base noQuantum N) :=
  (Persistent.initialization (model := executionModel N) base N).seq
    (Sampling.prepare (Persistent.context base N) (noQuantumStorage base noQuantum N) N)

/-- Actual initialization supplies zero in every complete store and reference block. -/
lemma ready_seeded {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((executionModel N).HiddenState × History)) :
    BasisSeeded.Holds (bank base noQuantum N).quantumLayout.zeroLabel
      ((ready base noQuantum N).execute environment Reference state) :=
  BasisSeeded.seq
    (environment := environment) (Persistent.initialization (model := executionModel N) base N)
    (Sampling.prepare (Persistent.context base N) (noQuantumStorage base noQuantum N) N)
    _ state
    (sampling_prepare_seeded
      (environment := environment) (Persistent.context base N) (noQuantumStorage base noQuantum N)
      N ((Persistent.initialization (model := executionModel N) base N).execute
        environment Reference state))

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.Initialized
