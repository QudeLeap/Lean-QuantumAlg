/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Capacity.Mask
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Program

/-!
# The actual capacity-only packed sampler

Each paid decoder contributes the low active word of its actual capacity
proposal. The normal comparison and first-accepted scan keeps the original
order. The same original GCD decision writes the complete query parameter.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Width is public and each original proposal owns a full-capacity word before masking. -/
abbrev SampleShape (width : Nat) : CShape := .bits (residueProposalCount * width)

/-- Pay for decoding, masking, and then the original eligibility calculation. -/
def maskedPrefix (sample : CInputRef ctx (SampleShape width))
    (proposal : Fin residueProposalCount) (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width) :
    Circuit model ctx ctx :=
  .seq (TerminalDecode.intoFromBitRefs .littleEndian
    (PackedSample.proposalRefs sample proposal) scratch.candidate)
    (.seq (BitWord.instruction (Mask.lowOp mask scratch.candidate))
      (Proposal.comparisonBody shared scratch))

/-- The fixed slot updates the original native first-accepted selector. -/
def slot (sample : CInputRef ctx (SampleShape width))
    (proposal : Fin residueProposalCount) (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width) :
    Circuit model ctx ctx :=
  .seq (maskedPrefix sample proposal mask shared scratch)
    (FirstAccepted.circuit (Proposal.selectorInputs scratch) shared.selector)

/-- The original chronological fixed slot order, at the public capacity. -/
def fold (sample : CInputRef ctx (SampleShape width))
    (mask : CInputRef ctx (.unsignedWord width))
    (shared : Proposal.SharedRefs ctx width) (scratch : Proposal.ScratchRefs ctx width) :
    List (Fin residueProposalCount) → Circuit model ctx ctx
  | [] => .id ctx
  | proposal :: rest => .seq (slot sample proposal mask shared scratch) (fold sample mask
      shared scratch rest)

/-- These two source consumers share the actual same caller-owned capacity frame. -/
abbrev maskContext {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :=
  ctx.addWorkspace ctx.canonicalFreshKey (.unsignedWord width) ctx.canonicalFreshKey_fresh

private def maskCell {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :
    CWriteRef (maskContext ctx width) (.unsignedWord width) :=
  CWriteRef.workspaceHead ctx ctx.canonicalFreshKey (.unsignedWord width)
    ctx.canonicalFreshKey_fresh

/-- The mask owner reuses scratch which the downstream proposals overwrite. -/
def maskRefs (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    Mask.Refs (Layout.context (maskContext ctx width) width) width where
  modulus := Layout.underRead
    (modulus.underWorkspace ctx.canonicalFreshKey (.unsignedWord width)
      ctx.canonicalFreshKey_fresh) width
  zero := (Layout.shared (maskContext ctx width) width).zero
  counter := Layout.extendedCell (maskContext ctx width) width
  activeWidth := Layout.modulusCell (maskContext ctx width) width
  flag := Layout.positiveCell (maskContext ctx width) width
  mask := Layout.underWrite (maskCell ctx width) width

/-- Replace the modulus loader with a real copy of the original complete input word. -/
def copyModulus (refs : Mask.Refs ctx width) :
    ClassicalOp (.unsignedWord (width + 1)) (.unsignedWord (width + 1)) ctx ctx :=
  .wordUnary .copy (width + 1) ctx refs.modulus refs.activeWidth

/-- The original scan and GCD decision consume the same stored input modulus. -/
def prepareBody (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CInputRef ctx (SampleShape width))
    (output : CWriteRef ctx (ParameterShape width)) : Circuit model
      (Layout.context (maskContext ctx width) width)
      (Layout.context (maskContext ctx width) width) :=
  let inside := maskContext ctx width
  let refs := maskRefs modulus
  let liftedSample := Layout.underRead
    (sample.underWorkspace ctx.canonicalFreshKey (.unsignedWord width)
      ctx.canonicalFreshKey_fresh) width
  let liftedOutput := Layout.underWrite
    (output.underWorkspace ctx.canonicalFreshKey (.unsignedWord width)
      ctx.canonicalFreshKey_fresh) width
  .seq (Mask.code refs)
    (.seq (BitWord.instruction (copyModulus refs))
      (.seq (fold liftedSample (FirstAccepted.cellRead refs.mask)
        (Layout.shared inside width) (Layout.scratch inside width)
        (List.ofFn (fun proposal : Fin residueProposalCount => proposal)))
        (Decision.circuit (Layout.shared inside width) (Layout.scratch inside width)
          (Layout.gcdResultCell inside width) liftedOutput)))

/-- Retain the original caller frame and allocate just one additional lexical mask word. -/
def prepare (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CInputRef ctx (SampleShape width))
    (output : CWriteRef ctx (ParameterShape width)) : Circuit model ctx ctx :=
  .workspace ctx ctx.canonicalFreshKey (.unsignedWord width) ctx.canonicalFreshKey_fresh
    (Program.scopes (maskContext ctx width) width (prepareBody modulus sample output))

/-- The actual paid draw writes the complete capacity sample before the original scan. -/
def draw (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (SampleShape width))
    (output : CWriteRef ctx (ParameterShape width)) : Circuit model ctx ctx :=
  .seq (BitWord.Random.code sample) (prepare modulus (FirstAccepted.cellRead sample) output)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity
