/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Scoped
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Scoped.Word
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Resources
import Lean.Elab.Tactic.Omega

/-! # Path resources of the actual stage beside the live inverse frame

The placed head and measured tail retain their native events. The middle
power calculation is paid in the full inner context. Its live workspace
coexists with the inverse frame, without adding any physical qubits.
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage

open Execution Execution.Instrument ClassicalWorkspace
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Exponentiation.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction

noncomputable section

section Placed

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat) {inner : RuntimeCtx .quantum}
  (extension : WorkspacePrefix (StageCtx caller noQuantum m ell width) inner)

variable (inverse : Bool) {bits : Nat}
  (outputs : Fin bits → CWriteRef (StageCtx caller noQuantum m ell width) (.finite 2))
  (base : CInputRef inner (.unsignedWord width))
  (modulus : CInputRef inner (.unsignedWord (width + 1))) (position : Fin bits)

private abbrev scopedPower : Circuit model inner inner :=
  Power.program (oracles := .empty) (services := .empty) (Physical.qubits width)
    (placed_wires caller noQuantum m ell width extension) position.rev.val (frame width)
    base modulus

private abbrev scopedStage : Circuit model inner inner :=
  programIn caller noQuantum m ell width extension inverse outputs base modulus position

private abbrev scopedTail :
    Circuit model (StageCtx caller noQuantum m ell width)
      (StageCtx caller noQuantum m ell width) false :=
  stageTail caller noQuantum m ell width inverse outputs position

/-- The placed stage retains the entire paid body and both placement nodes. -/
lemma programIn_size : (scopedStage caller noQuantum m ell width extension
    inverse outputs base modulus position).size ≤
    (if width = 0 then 1 else
      2 * (width * (MAC.rowSizeBound width + 1) + 1) + 6 * width + 146) +
      6 * position.val + 18 := by
  have paid := Power.power_program_size
    (ctx := inner) (Data := Physical.Registers width) (encoding := Physical.encoding width)
    (width := width) (oracles := .empty) (services := .empty)
    (Physical.qubits width) (placed_wires caller noQuantum m ell width extension) (frame width)
    base modulus position.rev.val
  let powerCode := scopedPower caller noQuantum m ell width extension base modulus position
  let tailCode := scopedTail caller noQuantum m ell width inverse outputs position
  change powerCode.size ≤ _ at paid
  have measured : tailCode.size ≤ 6 * position.val + 12 :=
    stageTail_size_le caller noQuantum m ell width inverse outputs position
  change 1 + (1 + (headCode caller noQuantum m ell width).size) +
    (1 + powerCode.size + (1 + tailCode.size)) ≤ _
  rw [headCode_size]
  omega

/-- The actual timed path preserves dependency order through both embeddings. -/
lemma programIn_quantumTime (path : (scopedStage caller noQuantum m ell width extension
    inverse outputs base modulus position).Path) :
    (scopedStage caller noQuantum m ell width extension
    inverse outputs base modulus position).quantumTime path ≤
      (2 * width * (88 * width + 11) + 3 * width) + position.val + 3 := by
  have paid := Power.power_program_allPath_quantumDepth
    (ctx := inner) (Data := Physical.Registers width) (encoding := Physical.encoding width)
    (width := width) (oracles := .empty) (services := .empty)
    (Physical.qubits width) (placed_wires caller noQuantum m ell width extension) (frame width)
    base modulus position.rev.val path.2.1
  have measured : (scopedTail caller noQuantum m ell width inverse outputs position).quantumTime
      path.2.2 ≤ position.val + 2 :=
    stageTail_quantumTime caller noQuantum m ell width inverse outputs position path.2.2
  change (scopedPower caller noQuantum m ell width extension
    base modulus position).quantumTime path.2.1 ≤ _ at paid
  change 1 + ((scopedPower caller noQuantum m ell width extension
      base modulus position).quantumTime path.2.1 +
      (scopedTail caller noQuantum m ell width inverse outputs position).quantumTime path.2.2) ≤ _
  omega

/-- Every path accounts for the inverse frame and the paid Power scratch in the same context. -/
lemma programIn_resident (path : (scopedStage caller noQuantum m ell width extension
    inverse outputs base modulus position).Path) :
    (scopedStage caller noQuantum m ell width extension
    inverse outputs base modulus position).peakResidentSpace path ≤
      extraSpace width + inner.residentSpace := by
  have paid := Power.power_program_resident
    (ctx := inner) (Data := Physical.Registers width) (encoding := Physical.encoding width)
    (width := width) (oracles := .empty) (services := .empty)
    (Physical.qubits width) (placed_wires caller noQuantum m ell width extension) (frame width)
    base modulus position.rev.val path.2.1
  change (scopedPower caller noQuantum m ell width extension
    base modulus position).peakResidentSpace path.2.1 ≤
      extraSpace width + inner.residentSpace at paid
  have floor : inner.residentSpace ≤ extraSpace width + inner.residentSpace :=
    fun _ => Nat.le_add_left _ _
  let placement := extension.contextEmbedding
  let headChild := headCode caller noQuantum m ell width
  let tailChild := scopedTail caller noQuantum m ell width inverse outputs position
  let headCode := Circuit.embed (allowAllocation := true) placement headChild
  let tailCode := Circuit.embed (allowAllocation := true) placement tailChild
  let powerCode := scopedPower caller noQuantum m ell width extension base modulus position
  change (headCode.seq (powerCode.seq tailCode)).peakResidentSpace path ≤ _
  rw [Circuit.peakResidentSpace_seq headCode (powerCode.seq tailCode) path,
    Circuit.peakResidentSpace_seq powerCode tailCode path.2]
  have first : headCode.peakResidentSpace path.1 = inner.residentSpace :=
    Circuit.peakResidentSpace_embed placement headChild path.1
  have last : tailCode.peakResidentSpace path.2.2 = inner.residentSpace :=
    Circuit.peakResidentSpace_embed placement tailChild path.2.2
  rw [first, last]
  exact SpacePool.max_le floor (SpacePool.max_le paid floor)

/-- The same peak takes the original auxiliary roles of the resident inverse frame. -/
lemma programIn_auxiliary (path : (scopedStage caller noQuantum m ell width extension
    inverse outputs base modulus position).Path) :
    (scopedStage caller noQuantum m ell width extension
    inverse outputs base modulus position).peakAuxiliarySpace path ≤
      extraSpace width + inner.auxiliarySpace := by
  have paid := Power.power_program_auxiliary
    (ctx := inner) (Data := Physical.Registers width) (encoding := Physical.encoding width)
    (width := width) (oracles := .empty) (services := .empty)
    (Physical.qubits width) (placed_wires caller noQuantum m ell width extension) (frame width)
    base modulus position.rev.val path.2.1
  change (scopedPower caller noQuantum m ell width extension
    base modulus position).peakAuxiliarySpace path.2.1 ≤
      extraSpace width + inner.auxiliarySpace at paid
  have floor : inner.auxiliarySpace ≤ extraSpace width + inner.auxiliarySpace :=
    fun _ => Nat.le_add_left _ _
  let placement := extension.contextEmbedding
  let headChild := headCode caller noQuantum m ell width
  let tailChild := scopedTail caller noQuantum m ell width inverse outputs position
  let headCode := Circuit.embed (allowAllocation := true) placement headChild
  let tailCode := Circuit.embed (allowAllocation := true) placement tailChild
  let powerCode := scopedPower caller noQuantum m ell width extension base modulus position
  change (headCode.seq (powerCode.seq tailCode)).peakAuxiliarySpace path ≤ _
  rw [Circuit.peakAuxiliarySpace_seq headCode (powerCode.seq tailCode) path,
    Circuit.peakAuxiliarySpace_seq powerCode tailCode path.2]
  have first : headCode.peakAuxiliarySpace path.1 = inner.auxiliarySpace :=
    Circuit.peakAuxiliarySpace_embed placement headChild path.1
  have last : tailCode.peakAuxiliarySpace path.2.2 = inner.auxiliarySpace :=
    Circuit.peakAuxiliarySpace_embed placement tailChild path.2.2
  rw [first, last]
  exact SpacePool.max_le floor (SpacePool.max_le paid floor)

/-- The real native trace contains the placed H, paid power and placed measured tail. -/
lemma programIn_trace (path : (scopedStage caller noQuantum m ell width extension
    inverse outputs base modulus position).Path) :
    (scopedStage caller noQuantum m ell width extension
    inverse outputs base modulus position).eventTrace path =
      [.gate .singleQubit] ++ ((scopedPower caller noQuantum m ell width extension
        base modulus position).eventTrace path.2.1 ++
        (scopedTail caller noQuantum m ell width inverse outputs position).eventTrace path.2.2) :=
  rfl

/-- The general ledger includes every native event on the actual scoped path. -/
lemma programIn_count (path : (scopedStage caller noQuantum m ell width extension
    inverse outputs base modulus position).Path) :
    ((scopedStage caller noQuantum m ell width extension
    inverse outputs base modulus position).eventTrace path).length ≤
      2 * width * (90 * width + 14) + 3 * width +
        (if width = 0 then 0 else 5 + (30 * width + 72) + (1 + 3 * position.rev.val)) +
        position.val + 4 := by
  have paid := Power.power_program_allPath_count
    (ctx := inner) (Data := Physical.Registers width) (encoding := Physical.encoding width)
    (width := width) (oracles := .empty) (services := .empty)
    (Physical.qubits width) (placed_wires caller noQuantum m ell width extension) (frame width)
    base modulus position.rev.val path.2.1
  have measured : ((scopedTail caller noQuantum m ell width inverse outputs position).eventTrace
      path.2.2).length ≤ position.val + 3 :=
    stageTail_count caller noQuantum m ell width inverse outputs position path.2.2
  change ((scopedPower caller noQuantum m ell width extension
    base modulus position).eventTrace path.2.1).length ≤ _ at paid
  rw [programIn_trace]
  simp only [List.length_append, List.length_singleton]
  omega

/-- The original feedback and measurement contribute no classical operation. -/
lemma programIn_classical_eq (path : (scopedStage caller noQuantum m ell width extension
    inverse outputs base modulus position).Path) :
    Reduction.classicalOperations ((scopedStage caller noQuantum m ell width extension
    inverse outputs base modulus position).eventTrace path) =
      Reduction.classicalOperations ((scopedPower caller noQuantum m ell width extension
    base modulus position).eventTrace path.2.1) := by
  let tailCode := scopedTail caller noQuantum m ell width inverse outputs position
  have tailEvents : Reduction.classicalOperations (tailCode.eventTrace path.2.2) = 0 :=
    stageTail_classical caller noQuantum m ell width inverse outputs position path.2.2
  rw [programIn_trace, Reduction.classicalOperations_append, Reduction.classicalOperations_append]
  change 0 + (_ + Reduction.classicalOperations (tailCode.eventTrace path.2.2)) = _
  rw [tailEvents, Nat.zero_add, Nat.add_zero]

/-- The same placed stage path retains the original odd quantum and classical ledgers. -/
lemma programIn_odd_path {path : (scopedStage caller noQuantum m ell width extension
    inverse outputs base modulus position).Path}
    (paid : Power.OddBounds (oracles := .empty) (services := .empty) width position.rev.val
      ((scopedPower caller noQuantum m ell width extension
    base modulus position).eventTrace path.2.1) ((scopedPower caller noQuantum m ell width extension
    base modulus position).quantumTime path.2.1)) :
    OddBounds width position.rev.val position.val
      ((scopedStage caller noQuantum m ell width extension
        inverse outputs base modulus position).eventTrace path)
      ((scopedStage caller noQuantum m ell width extension
    inverse outputs base modulus position).quantumTime path) := by
  let tailCode := scopedTail caller noQuantum m ell width inverse outputs position
  have measured := (Capacity.capacity_quantum_pool_le (tailCode.eventTrace path.2.2)).trans
    (stageTail_pool caller noQuantum m ell width inverse outputs position path.2.2)
  refine ⟨?_, ?_, ?_⟩
  · rw [programIn_trace, Reduction.quantumEvents_append, Reduction.quantumEvents_append,
      ResourcePool.ofList_append, ResourcePool.ofList_append]
    change Measured.Resources.oneQubit + (_ + _) ≤ _
    exact add_le_add (le_refl _) (add_le_add paid.1 measured)
  · have measuredTime : tailCode.quantumTime path.2.2 ≤ position.val + 2 :=
      stageTail_quantumTime caller noQuantum m ell width inverse outputs position path.2.2
    have childTime := paid.2.1
    change 1 + ((scopedPower caller noQuantum m ell width extension
      base modulus position).quantumTime path.2.1 + tailCode.quantumTime path.2.2) ≤ _
    omega
  · exact (programIn_classical_eq caller noQuantum m ell width extension
      inverse outputs base modulus position path).trans_le paid.2.2

end Placed

section Positive

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

private lemma recorded_power_path (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (Outer caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (modulus : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 2)))
    (position : Fin bits) (environment : model.Environment) :
    let extension := inverseExtension caller noQuantum m ell width
    let chosen := actualIn caller noQuantum m ell (width + 1) extension inverse outputs
      base modulus position environment
    let child := Power.positiveActual (oracles := .empty) (services := .empty)
      (Physical.layout (width + 1)) (Physical.qubits (width + 1))
      (placed_wires caller noQuantum m ell (width + 1) extension) base modulus
      position.rev.val environment
    letI : Fintype chosen.1 := chosen.2.1
    let : Fintype child.1 := child.2.1
    ∀ original (outcome : chosen.1),
      (chosen.2.2.record original outcome).2.2.1 =
        (child.2.2.record original outcome.2.1).2 := by
  dsimp only
  intro original outcome
  let extension := inverseExtension caller noQuantum m ell width
  let child := Power.positiveActual (oracles := .empty) (services := .empty)
    (Physical.layout (width + 1)) (Physical.qubits (width + 1))
    (placed_wires caller noQuantum m ell (width + 1) extension) base modulus
    position.rev.val environment
  let : Fintype child.1 := child.2.1
  let stageOutcome : child.1 := outcome.2.1
  let childPath (record : Store (Inner caller noQuantum m ell width) × model.HiddenState) :=
    (child.2.2.record record stageOutcome).2
  let afterHead := scopedHeadRecord caller noQuantum m ell width environment original
  change childPath afterHead = childPath original
  exact congrArg childPath (head_record_in caller noQuantum m ell width environment original)

/-- A nonzero stage outcome in the actual inverse frame inherits the paid odd bounds. -/
lemma positive_odd_bounds_in (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (Outer caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (modulus : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 2)))
    (position : Fin bits) (environment : model.Environment) (large : 5 ≤ width + 1)
    (store : Store (Inner caller noQuantum m ell width))
    (positive : 0 < (store.read modulus).toNat)
    (strict : (store.read modulus).toNat < 2 ^ (width + 1))
    (odd : (BitVec.ofNat (width + 1) (store.read modulus).toNat).getLsbD 0 = true) :
    let extension := inverseExtension caller noQuantum m ell width
    let chosen := actualIn caller noQuantum m ell (width + 1) extension inverse outputs
      base modulus position environment
    let code := programIn caller noQuantum m ell (width + 1) extension inverse outputs
      base modulus position
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      OddBounds (width + 1) position.rev.val position.val
        (code.eventTrace (chosen.2.2.record (store, hidden) outcome).2)
        (code.quantumTime (chosen.2.2.record (store, hidden) outcome).2) := by
  dsimp only
  intro hidden outcome
  let extension := inverseExtension caller noQuantum m ell width
  have paid := physical_power_odd (Inner caller noQuantum m ell width) width
    (placed_wires caller noQuantum m ell (width + 1) extension) large base modulus
    position.rev.val environment store positive strict odd hidden outcome.2.1
  rcases paid with zero | bounded
  · left
    exact (positive_operator_in caller noQuantum m ell width inverse outputs base modulus
      position environment (store, hidden) outcome).trans
        (sandwich_zero (R := (Inner caller noQuantum m ell width).register) _ _ _ zero)
  · right
    let chosen := actualIn caller noQuantum m ell (width + 1) extension inverse outputs
      base modulus position environment
    let : Fintype chosen.1 := chosen.2.1
    let path := (chosen.2.2.record (store, hidden) outcome).2
    have samePath := recorded_power_path caller noQuantum m ell width inverse outputs base
      modulus position environment (store, hidden) outcome
    refine programIn_odd_path caller noQuantum m ell (width + 1) extension
      inverse outputs base modulus position (path := path) ?_
    rw [samePath]
    exact bounded

end Positive

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage
