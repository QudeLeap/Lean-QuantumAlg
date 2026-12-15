/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Batch
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Size
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Size
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Range
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size

/-! # Static sizes of the actual runtime batch setup and output selection -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution EncodedBit EkeraHastadStyle.Canonical ClassicalRoutines
open scoped BigOperators

variable {base : RuntimeCtx .quantum} (noQuantum : base.quantumWires = [])
  {N count : Nat} (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

/-- The four native input writes precede the complete width-only modular power. -/
lemma setupBatch_size [Configuration] (batch : Fin count) :
    (setupBatch base noQuantum N modulus count batch).size = 18 * (arithmeticBits N + 1) + 20 := by
  simp only [setupBatch, Trial.setup, Modular.NativePower.Target.code, Circuit.circuit_seq_size,
    BitWord.instruction, Circuit.circuit_classical_size, Modular.NativePower.Runtime.into_size,
    Modular.NativePower.Runtime.codeSize]
  omega

/-- A member's syntax is bounded by its actual streams and physical restart. -/
def memberSizeLimit (N : Nat) : Nat :=
  ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.roundSizeLimit
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)

private lemma member_size_le [Configuration] (batch : Fin count)
    (index : Fin membersPerBatch) :
    (member base noQuantum N modulus count batch index).size ≤ memberSizeLimit N :=
  ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.round_size_le
    (callerContext base N count) (caller_noQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
    (FirstAccepted.cellRead (frameCells base N count).generator)
    (FirstAccepted.cellRead (frameCells base N count).target)
    (frameModulus N count modulus) (packedRef base N count batch index)

/-- The chronological batch counts each stored member, with one additional sequence node. -/
lemma members_size_le [Configuration] (batch : Fin count) :
    (members base noQuantum N modulus count batch).size ≤
      1 + membersPerBatch * (memberSizeLimit N + 1) :=
  Circuit.forRange_size_le membersPerBatch (memberSizeLimit N)
    (member base noQuantum N modulus count batch)
    (member_size_le noQuantum modulus batch)

private lemma optional_selection_size {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}
    (input : CInputRef ctx (.option (.unsignedWord width)))
    (refs : FirstAccepted.Direct.Optional.Refs ctx width) :
    (FirstAccepted.Direct.Optional.into (model := model) input refs).size = 9 := by
  simp only [FirstAccepted.Direct.Optional.into, FirstAccepted.Direct.into,
    FirstAccepted.Direct.pendingArm,
    Circuit.circuit_seq_size, Circuit.circuit_ifBit_size]; rfl

private lemma optional_fold_size {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width count : Nat}
    (inputs : Fin count → CInputRef ctx (.option (.unsignedWord width)))
    (refs : FirstAccepted.Direct.Optional.Refs ctx width) :
    (FirstAccepted.Direct.Optional.Fold.into (model := model) inputs refs).size = 1 + 10 * count :=
  by
    rw [FirstAccepted.Direct.Optional.Fold.into, Circuit.forRange_size]
    have total : (∑ _ : Fin count, (9 : Nat)) = count * 9 := by simp
    simp only [optional_selection_size, total]
    omega

private lemma optional_body_size {model : ExecutionModel} [BitWord.Selected model]
    {ctx inner : RuntimeCtx model.kind} {width count : Nat}
    (inputs : Fin count → CInputRef ctx (.option (.unsignedWord width)))
    (output : CWriteRef ctx (.option (.unsignedWord width)))
    (cells : ClassicalWorkspace.Cells inner (FirstAccepted.Direct.Optional.Allocation.shapes width))
    (transport : ClassicalWorkspace.Transport ctx inner) :
    (FirstAccepted.Direct.Optional.Allocation.body (model := model) inputs output cells
      transport).size = 10 * count + 3 := by
  rw [FirstAccepted.Direct.Optional.Allocation.body, Circuit.circuit_seq_size, optional_fold_size]
  simp only [BitWord.instruction, Circuit.circuit_classical_size]
  omega

private lemma optionalAllocated_size {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width count : Nat}
    (inputs : Fin count → CInputRef ctx (.option (.unsignedWord width)))
    (output : CWriteRef ctx (.option (.unsignedWord width))) :
    (FirstAccepted.Direct.Optional.Allocation.into (model := model) inputs output).size =
      10 * count + 6 := by
  let shapes := FirstAccepted.Direct.Optional.Allocation.shapes width
  have allocated := ClassicalWorkspace.withCells_size ctx shapes
    (fun cells _ transport _ =>
      FirstAccepted.Direct.Optional.Allocation.body (model := model) inputs output cells transport)
    (10 * count + 3) (fun cells _ transport _ => optional_body_size inputs output cells transport)
  exact allocated.trans (by
    have length : shapes.length = 3 := rfl
    rw [length]
    omega)

/-- All stored candidate arms and the three actual optional-selector workspaces are counted. -/
lemma select_size [Configuration] :
    (select base noQuantum N count).size = 10 * count + 6 :=
  optionalAllocated_size (model := Model) _ _

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
