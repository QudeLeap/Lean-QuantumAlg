/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Parameters
import all QuantumAlg.Components.Classical.FirstAccepted.Circuit
import all QuantumAlg.Components.Classical.FirstAccepted.StoreSemantics
import all QuantumAlg.Core.Execution.Store.Read

/-! # Persistent cells and nominal clear and pack shared by Shor factor scans -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.NativeFactorScan

open Execution ClassicalRoutines

noncomputable section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {N : Nat}

/-- Actual persistent latches, decoded candidate and the single shared Boolean scratch cell. -/
structure Cells (ctx : RuntimeCtx kind) (N : Nat) where
  candidate : CWriteRef ctx (.product .bit (.unsignedWord (modulusBits N)))
  accepted : CWriteRef ctx .bit
  selected : CWriteRef ctx (.unsignedWord (modulusBits N))
  scratch : CWriteRef ctx .bit

/-- The existing native selector reads only the actual decoded candidate cell. -/
def selectorInputs (cells : Cells ctx N) : FirstAccepted.Inputs ctx (modulusBits N) where
  eligible := .first (.storage cells.candidate.toCStorageRef)
  candidate := .second (.storage cells.candidate.toCStorageRef)

/-- The actual available bit is overwritten by the following conjunction in the same cell. -/
def selectorRefs (cells : Cells ctx N) : FirstAccepted.Refs ctx (modulusBits N) where
  accepted := cells.accepted
  selected := cells.selected
  available := cells.scratch
  take := cells.scratch

/-- Clear the persistent latch by a real closed Boolean instruction before the first visit. -/
def clearAcceptedOp (cells : Cells ctx N) : ClassicalOp (.product .bit .bit) .bit ctx ctx :=
  .bit .xor ctx (.product (.storage cells.accepted.toCStorageRef)
    (.storage cells.accepted.toCStorageRef)) cells.accepted

/-- Read both persistent latches and materialize the actual final optional factor. -/
def packOp (cells : Cells ctx N)
    (result : CWriteRef ctx (.option (.unsignedWord (modulusBits N)))) :
    ClassicalOp (.product .bit (.unsignedWord (modulusBits N)))
      (.option (.unsignedWord (modulusBits N))) ctx ctx :=
  .packOption ctx (.product (.storage cells.accepted.toCStorageRef)
    (.storage cells.selected.toCStorageRef)) result

/-- All persistent latch conditions used internally by a complete actual visit. -/
structure Separated (cells : Cells ctx N)
    (result : CWriteRef ctx (.option (.unsignedWord (modulusBits N)))) : Prop where
  selector : FirstAccepted.Separated (selectorInputs cells) (selectorRefs cells)
  candidateAccepted : cells.candidate.key ≠ cells.accepted.key
  candidateSelected : cells.candidate.key ≠ cells.selected.key
  resultAccepted : result.key ≠ cells.accepted.key
  resultSelected : result.key ≠ cells.selected.key

/-- Interpretation of the two actual persistent latches as the final nominal result. -/
def latchValue (cells : Cells ctx N) (store : Store ctx) :
    CShape.Value (.option (.unsignedWord (modulusBits N))) :=
  CShape.packOption (.product (store.read (.storage cells.accepted.toCStorageRef))
    (store.read (.storage cells.selected.toCStorageRef)))

/-- The actual initial XOR produces the absent latch result for every original store. -/
lemma clear_latchValue (cells : Cells ctx N) (store : Store ctx) :
    latchValue cells (store.applyOp (clearAcceptedOp cells)) = .optionNone := by
  have actual : (store.applyOp (clearAcceptedOp cells)).read
      (.storage cells.accepted.toCStorageRef) = .bit false := by
    refine (Store.read_applyOp_output store (clearAcceptedOp cells)).trans ?_
    change Resource.BitOpcode.eval .xor
      (.product (store.read (.storage cells.accepted.toCStorageRef))
        (store.read (.storage cells.accepted.toCStorageRef))) = .bit false
    cases store.read (.storage cells.accepted.toCStorageRef) with
    | bit value => cases value <;> rfl
  change CShape.packOption (.product _ _) = _
  rw [actual]
  rfl

/-- The final real option instruction writes exactly the represented persistent latch value. -/
lemma pack_result (cells : Cells ctx N)
    (result : CWriteRef ctx (.option (.unsignedWord (modulusBits N)))) (store : Store ctx) :
    (store.applyOp (packOp cells result)).read (.storage result.toCStorageRef) =
      latchValue cells store :=
  Store.read_applyOp_output store (packOp cells result)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.NativeFactorScan
