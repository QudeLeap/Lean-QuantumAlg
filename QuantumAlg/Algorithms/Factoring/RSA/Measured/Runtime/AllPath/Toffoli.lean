/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.AllPath.Toffoli.Power
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Resources
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Scoped.Resources
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Program
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Scoped
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Program
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Program
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.Resources
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Resources
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.EventCount
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Source.Context
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Program
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Physical
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.AllPath
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Pool.Opening
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Program

/-! # Native gate counts on arbitrary stored paths of the two measured streams -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution MAU.Exponentiation.Gidney.Measured.Runtime

variable {ctx : RuntimeCtx .quantum} {width : Nat}

namespace NativeBound

section MemberCosts

open MAU.Multiplication.Gidney.Measured

open ShortDLP.CompiledMAU.Recycling.Measured
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime

variable (gate : AlgorithmGate.Coordinate)

def stageLimit (gate : AlgorithmGate.Coordinate) (w bits : Nat) : Nat :=
  1 + (powerLimit gate w + (bits + 3))

lemma suffix {bits : Nat} (stages : Fin bits → Circuit Model ctx ctx)
    (limit : Nat) (each : ∀ i, NativeBound gate (stages i) limit) :
    ∀ (remaining position : Nat) (fits : position + remaining ≤ bits),
      NativeBound gate (Stream.suffixOf stages remaining position fits) (remaining * limit) := by
  intro remaining
  induction remaining with
  | zero =>
      intro position fits
      rw [Nat.zero_mul]
      exact fun _ => Nat.le_refl 0
  | succ remaining ih =>
      intro position fits
      exact ((each ⟨position, by omega⟩).seq (ih (position + 1) (by omega))).relax
        (by rw [Nat.succ_mul, Nat.add_comm])

variable (caller : RuntimeCtx .quantum) (quiet : caller.quantumWires = []) (m ell w : Nat)
  (large : 2 ≤ w) (generator target : CInputRef caller (.unsignedWord w))
  (modulus : CInputRef caller (.unsignedWord (w + 1)))

/-- The inverse's three classical cells leave every stored path's gate count unchanged. -/
private lemma atScope {limit : Nat}
    {body : Circuit Model (Inputs.Ctx ctx width) (Inputs.Ctx ctx width)}
    (inside : NativeBound gate body limit) :
    NativeBound gate (Inputs.scope ctx width body) limit := fun path => inside path

include large in
/-- The first stream and the embedded inverse stream use the same placed-stage budget. -/
lemma placed {frame : RuntimeCtx .quantum} {bits : Nat}
    (location : ContextEmbedding (Stage.StageCtx caller quiet m ell w) frame)
    (wires : (Physical.qubits w).toQuantum.wires = frame.quantumLayout.wires)
    (outputs : Fin bits → CWriteRef (Stage.StageCtx caller quiet m ell w) (.finite 2))
    (base : CInputRef frame (.unsignedWord w)) (input : CInputRef frame (.unsignedWord (w + 1)))
    (index : Fin bits) :
    NativeBound gate
      ((Circuit.embed (model := Model) location (Stage.headCode caller quiet m ell w)).seq
        ((Power.program (ctx := frame) (Data := Physical.Registers w)
          (encoding := Physical.encoding w) (width := w)
          (oracles := .empty) (services := .empty) (Physical.qubits w)
          wires index.rev.val (Stage.frame w) base input).seq
          (.embed location (stageTail caller quiet m ell w true outputs index))))
      (stageLimit gate w bits) := by
  let start : Circuit Model frame frame :=
    .embed location (Stage.headCode caller quiet m ell w)
  let finish : Circuit Model frame frame :=
    .embed location (stageTail caller quiet m ell w true outputs index)
  have prepare : NativeBound gate start 1 := events (fun _ => Nat.le_refl 1)
  have measured : NativeBound gate finish (bits + 3) := events fun path =>
    (Stage.stageTail_count caller quiet m ell w true outputs index path).trans
      (Nat.add_le_add_right (Nat.le_of_lt index.isLt) 3)
  have paid := power gate (ctx := frame) (Data := Physical.Registers w)
    (encoding := Physical.encoding w) (width := w)
    (Physical.qubits w) wires base large (Stage.frame w) input index.rev.val
  exact prepare.seq (paid.seq measured)

include large in
lemma initial :
    NativeBound gate (Stream.program caller quiet m ell w generator modulus)
      ((ell + m) * stageLimit gate w (ell + m)) := by
  let output := firstCell caller quiet m ell w
  let source := Stream.input caller quiet m ell w generator
  let input := Stream.input caller quiet m ell w modulus
  let stage := Stage.program caller quiet m ell w true output source input
  exact suffix gate stage (stageLimit gate w (ell + m))
    (placed gate caller quiet m ell w large (ContextEmbedding.identity _)
      (context_wires caller quiet m ell w) output source input) (ell + m) 0 (by simp)

include large in
lemma secondary :
    NativeBound gate (Member.second caller quiet m ell w target modulus)
      (30 * w + 74 + ell * stageLimit gate w ell) := by
  let stage := Member.secondStage caller quiet m ell w modulus
  have each (index : Fin ell) : NativeBound gate (stage index) (stageLimit gate w ell) :=
    placed gate caller quiet m ell w large
      (Inputs.extension (width := w)).contextEmbedding
      (Stage.placed_wires caller quiet m ell w (Inputs.extension (width := w)))
      (secondCell caller quiet m ell w) (Member.inverseRead caller quiet m ell w)
      (Inputs.input (Stream.input caller quiet m ell w modulus)) index
  have prepare : NativeBound gate (Member.prepareInverse caller quiet m ell w target modulus)
      (30 * w + 74) :=
    events (Inputs.body_count (Stream.input caller quiet m ell w target)
      (Stream.input caller quiet m ell w modulus))
  have last := suffix gate stage (stageLimit gate w ell) each ell 0 (by simp)
  exact atScope gate (ctx := Stage.StageCtx caller quiet m ell w) (width := w) (prepare.seq last)

/-- Include both streams, inverse setup, actual packing and the complete bank reset. -/
def singleLimit (gate : AlgorithmGate.Coordinate) (m ell w : Nat) : Nat :=
  (ell + m) * stageLimit gate w (ell + m) + (30 * w + 74 + ell * stageLimit gate w ell) +
    1 + (2 * (2 * w + 4) + 3)

private lemma restart : NativeBound gate (Member.Trial.restart caller quiet m ell w modulus)
    (2 * (2 * w + 4) + 3) := by
  apply events
  intro path
  have first := CountBound.ofPool (BankReset.code caller quiet m ell w) _
    (BankReset.measuredBankReset_events caller quiet m ell w) path.1
  have last := CountBound.ofPool (Preparation.seedProgram w (context_wires caller quiet m ell w)
    (Stream.input caller quiet m ell w modulus)) _
    (Preparation.seedProgram_pool_le w (context_wires caller quiet m ell w)
      (Stream.input caller quiet m ell w modulus)) path.2
  rw [resetBudget_card] at first
  rw [seedBudget_card] at last
  change List.length (_ ++ _) ≤ _
  rw [List.length_append]
  exact Nat.add_le_add first last

include large in
lemma trial
    (result : CWriteRef caller (.bits (ShortDLP.CompiledMAU.Recycling.resultBits m ell))) :
    NativeBound gate (Member.Trial.round caller quiet m ell w generator target modulus result)
      (singleLimit gate m ell w) := by
  have sample := (initial gate caller quiet m ell w large generator modulus).seq
    (secondary gate caller quiet m ell w large target modulus)
  have pack : NativeBound gate (Member.Trial.pack caller quiet m ell w result) 1 :=
    events (fun _ => Nat.le_refl 1)
  exact (sample.seq pack).seq (restart gate caller quiet m ell w modulus)

end MemberCosts

open EkeraHastadStyle.Canonical ClassicalRoutines

variable (gate : AlgorithmGate.Coordinate)

private lemma memberBatch [Configuration] (base : RuntimeCtx .quantum)
    (quiet : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (wide : 2 ≤ arithmeticBits N) (count : Nat) (batch : Fin count) :
    NativeBound gate (members base quiet N modulus count batch)
      (membersPerBatch *
        singleLimit gate (shortLogBits N) (tradeoffBits N) (arithmeticBits N)) := by
  apply range membersPerBatch (member base quiet N modulus count batch)
    (singleLimit gate (shortLogBits N) (tradeoffBits N) (arithmeticBits N))
  intro index
  let cell := frameCells base N count
  exact trial gate (callerContext base N count) (caller_noQuantum base quiet N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) wide
    (FirstAccepted.cellRead cell.generator) (FirstAccepted.cellRead cell.target)
    (frameModulus N count modulus) (packedRef base N count batch index)

private lemma openingCount (w : Nat) :
    ResourcePool.count (.gate gate : Resource.Event Model)
      (preparationQuantumBudget w) = axis gate 0 0 1 := by
  cases gate <;> simp [preparationQuantumBudget, ResourcePool.ofCounts, axis]

/-- The same per-member allowance covers any positive number of complete batches. -/
lemma positive [Configuration] (base : RuntimeCtx .quantum)
    (quiet : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (specification : Input N) (wide : 2 ≤ arithmeticBits N) (later : Nat) :
    NativeBound gate (positiveCode base quiet N modulus specification later)
      (axis gate 0 0 1 + (later + 1) * (membersPerBatch *
        singleLimit gate (shortLogBits N) (tradeoffBits N) (arithmeticBits N))) := by
  intro path
  have whole := positive_gateCount_le_of_members base quiet N modulus specification later
    gate (membersPerBatch *
      singleLimit gate (shortLogBits N) (tradeoffBits N) (arithmeticBits N))
    (memberBatch gate base quiet N modulus wide (later + 1)) path
  rw [openingCount] at whole
  exact whole

end NativeBound

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
