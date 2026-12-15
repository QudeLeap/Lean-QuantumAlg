/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Classical.Recovery.OrderRecovery.Execution
import all QuantumAlg.Algorithms.Classical.Recovery.OrderRecovery.Execution
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Size
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Budget
import all QuantumAlg.Components.Classical.Modular.NativePower.Full.Resources
import all QuantumAlg.Components.Classical.Modular.NativePower.Resources
import all QuantumAlg.Components.Classical.TerminalDecode.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Core.Algorithm.Borrowed
import all QuantumAlg.Core.Execution.Circuit.Restoration
import all QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Core.Base.Accounting.Space
import QuantumAlg.Util.Entrypoint.Bootstrap

/-! # Literal resources of the original continued-fraction recovery -/

namespace QuantumAlg.ClassicalEndpoints.Recovery.OrderRecovery

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

open ClassicalRoutines.OrderRecovery.Native

/-- Independent finite continued-fraction recovery specification.

**Input.**
- Static modulus data $2 \le N \le 2^m$, one borrowed canonical residue $a<N$
  coprime to $N$, and arbitrary $t$ phase bits, including $t=0$.
- Validity constrains only supported local input stores and permits arbitrary
  mixtures and correlations with every external reference.
**Output.**
- The first accepted continued-fraction denominator, represented by an optional
  $(t+1)$-bit word, or an absent result when the finite scan accepts none. The complete
  output retains both the original input pair and this actual result cell.
**Resource budget.**
- At most $4(t+1)+4+2(t+1)(2m+18+6(t+1))$ literal classical operations.
- The independent width-indexed native envelope includes the padded phase
  decoder, denominator setup, at most $2(t+1)$ candidate visits with modular
  exponentiation, actual selected branches, and final option packing.
- Let $E=9(t+1)+2m+4+\max(t+1,8m+2)$. Resident classical storage is at most
  $m+t+(t+2)+E$ bits; auxiliary storage is at most $(t+2)+E$ bits.
  The retained optional result contributes $t+2$ bits. There are no quantum
  systems or quantum depth.
**Success.**
- Exact equality with the original finite recovery function holds with probability one. This does
  not assert least-order recovery or a nonempty result for every phase sample.
  Every borrowed input is restored jointly with every external reference.
**Source.**
- [Sho95, source.tex:1624-1635] describes continued-fraction order recovery.
  The finite first-acceptance semantics and concrete native allowances are
  project-derived refinements of that postprocessing step.
-/
@[expose] public def problem {modulusWidth phaseBits : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec modulusWidth) :
    Problem (.classical BitWord.model .empty) (Standard.pre (inputShape modulusWidth phaseBits))
      (Standard.post (inputShape modulusWidth phaseBits) (outputShape phaseBits))
      (outputShape phaseBits) :=
  let s := phaseBits + 1
  let w := modulusWidth
  let model := ExecutionModel.classical BitWord.model .empty
  let one : Resource.Event model → Nat → ResourcePool model := @ResourcePool.singleton model
  let pack : List (Resource.Event model) → ResourcePool model := @ResourcePool.ofList model
  let terminalBit := one (.classicalOperation (.wordUnary .shiftLeft s)) 1 +
    one (.classicalOperation (.wordUnary .increment s)) 1
  let initialized := ResourcePool.scale s terminalBit + (ResourcePool.scale s terminalBit +
    pack [.classicalOperation (.wordUnary .increment s),
      .classicalOperation (.wordUnary .increment w),
      .classicalOperation (.bit .not)])
  let multiply := (one (.classicalOperation (.mulFull w w)) 1 +
    one (.classicalOperation (.divRem (w + w) (w + 1))) 1) +
      one (.classicalOperation (.wordResize (w + 1) w)) 1
  let modulusBit := one (.classicalOperation (.wordUnary .shiftLeft (w + 1))) 1 +
    one (.classicalOperation (.wordUnary .increment (w + 1))) 1
  let power := one (.classicalOperation (.residueEncoding .unpack w)) 1 +
    (ResourcePool.scale (w + 1) modulusBit +
      (one (.classicalOperation (.wordUnary .increment w)) 1 +
      (ResourcePool.scale s (multiply + multiply) +
        one (.classicalOperation (.wordUnary .copy w)) 1)))
  let rejected := pack [.classicalOperation (.wordUnary .copy s),
    .classicalOperation (.wordUnary .copy s),
    .classicalOperation (.wordUnary .copy s), .classicalOperation (.wordUnary .copy s),
    .classicalOperation (.wordBinary .lessThan s)]
  let accepted := pack [.classicalOperation (.wordUnary .copy s), .classicalOperation (.bit .copy),
    .classicalOperation (.bit .not)]
  let candidate := pack [.classicalOperation (.divRem s s),
    .classicalOperation (.wordBinary .mulLow s),
    .classicalOperation (.wordBinary .add s)]
  let validation := pack [.classicalOperation (.wordBinary .lessThan s),
    .classicalOperation (.wordBinary .equal w),
    .classicalOperation (.bit .and)]
  let visit := candidate + ((power + validation) + ResourcePool.max rejected accepted)
  let extra := 9 * s + 2 * w + 4 + max s (8 * w + 2)
  { Witness := Unit
    valid := fun _ _ => valid (phaseBits := phaseBits) spec
    initialization := fun _ _ _ => True
    accepts := fun _ _ => accepts (phaseBits := phaseBits) spec
    successLB := fun _ _ => ⟨1, le_rfl⟩
    states := fun _ _ => []
    resources :=
      { events := initialized + (ResourcePool.scale (2 * s) visit +
          one (.classicalOperation (.nominalEncoding (.packOption s))) 1)
        resident := SpacePool.ofCounts [(.classicalBits, w + phaseBits + (phaseBits + 2) + extra)]
        auxiliary := SpacePool.ofCounts [(.classicalBits, phaseBits + 2 + extra)]
        codeSize := 28 * s + 72 + 4 * (w + 1) }
    quantumTimeLimit := 0 }

private lemma literal_events {width phases : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) :
    (problem (phaseBits := phases) spec).resources.events =
      eventEnvelope (.classical BitWord.model .empty) width phases := by
  ext event
  simp only [problem, eventEnvelope, initializationEnvelope, visitEnvelope, candidateEvents,
    validationEvents, selectionEnvelope, rejectionEvents, acceptanceEvents,
    ClassicalRoutines.Modular.NativePower.eventEnvelope,
    ClassicalRoutines.Modular.NativePower.exponentEnvelope,
    ClassicalRoutines.Modular.NativePower.bitEnvelope,
    ClassicalRoutines.Modular.NativePower.multiplyEnvelope,
    ClassicalRoutines.ConstantWord.envelope, ClassicalRoutines.ConstantWord.bitEnvelope,
    ClassicalRoutines.ConstantWord.shiftEvent, ClassicalRoutines.ConstantWord.incrementEvent,
    ClassicalRoutines.TerminalDecode.envelope, ClassicalRoutines.TerminalDecode.bitEnvelope,
    ClassicalRoutines.TerminalDecode.shiftEvent, ClassicalRoutines.TerminalDecode.incrementEvent]
  all_goals rfl

private lemma actual_resident {modulusWidth phaseBits : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec modulusWidth)
    (path : (code (phaseBits := phaseBits) spec).Path) :
    (code (phaseBits := phaseBits) spec).peakResidentSpace path ≤
      (problem (phaseBits := phaseBits) spec).resources.resident := by
  refine (nativeRecovery_retained_resident_le (model := .classical BitWord.model .empty) ⟨spec⟩
    (inputRef modulusWidth phaseBits)
    Standard.resultKey (Standard.resultFresh (inputShape modulusWidth phaseBits)) path).trans ?_
  intro axis
  cases axis
  simp [problem, Standard.pre, SpacePool.ofShape, SpacePool.spacePool_apply_ofCounts,
    extraClassicalBits]
  omega

private lemma actual_auxiliary {modulusWidth phaseBits : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec modulusWidth)
    (path : (code (phaseBits := phaseBits) spec).Path) :
    (code (phaseBits := phaseBits) spec).peakAuxiliarySpace path ≤
      (problem (phaseBits := phaseBits) spec).resources.auxiliary := by
  refine (nativeRecovery_retained_auxiliary_le (model := .classical BitWord.model .empty) ⟨spec⟩
    (inputRef modulusWidth phaseBits)
    Standard.resultKey (Standard.resultFresh (inputShape modulusWidth phaseBits)) path).trans ?_
  intro axis
  cases axis
  simp [problem, Standard.pre, SpacePool.ofShape, SpacePool.spacePool_apply_ofCounts,
    extraClassicalBits]
  omega

/-- The named native algorithm meets the independent source contract for every raw sample. -/
private lemma complete_correct {modulusWidth phaseBits : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec modulusWidth) :
    (algorithm (phaseBits := phaseBits) spec).Solves (problem (phaseBits := phaseBits) spec) := by
  constructor
  · intro environment _witness Reference input inputValid _initialization
    exact success_probability (phaseBits := phaseBits) spec environment input inputValid
  · intro _environment _witness _Reference _input _valid _initialization _requirement impossible
    cases impossible
  · intro environment _witness Reference input _valid _initialization
    apply AlgorithmRun.restoresBorrowed_of_circuit
    intro reference history _ state
    exact Circuit.borrowedRestored_of_noBorrowedQuantum
      (code (phaseBits := phaseBits) spec) environment (by rfl) reference state
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    rw [literal_events]
    exact nativeRecovery_retained_pool_le (model := .classical BitWord.model .empty) ⟨spec⟩
      (inputRef modulusWidth phaseBits)
      Standard.resultKey (Standard.resultFresh (inputShape modulusWidth phaseBits)) path
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    exact actual_resident (phaseBits := phaseBits) spec path
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    exact actual_auxiliary (phaseBits := phaseBits) spec path
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    exact le_of_eq (Circuit.quantumTime_classicalModel _ _)
  · exact le_of_eq (retainedCircuit_size (model := .classical BitWord.model .empty) ⟨spec⟩
      (inputRef modulusWidth phaseBits) Standard.resultKey
      (Standard.resultFresh (inputShape modulusWidth phaseBits)))

/-- The concrete first-acceptance implementation satisfies the complete literal contract. -/
@[entrypoint] public theorem main {modulusWidth phaseBits : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec modulusWidth) :
    ∃ candidate, Algorithm.Solves (allowAllocation := true) candidate
      (problem (phaseBits := phaseBits) spec) :=
  ⟨algorithm (phaseBits := phaseBits) spec, complete_correct spec⟩

end

end QuantumAlg.ClassicalEndpoints.Recovery.OrderRecovery
