/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Store.Ext
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Readout.Store
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.ChronologicalReadout

/-!
# Joint physical readout of the actual runtime member

The paid inverse producer preserves all original outer cells. Closing the
three actual workspaces retains both chronological output families in the
original fixed-vector readout [GN96, 9511007.tex:214-266].
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

noncomputable section

open Execution Execution.Instrument
open MAU.Multiplication.Gidney.Measured.Runtime
open ShortDLP.CompiledMAU.Recycling.Measured

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

/-- The outer projection and the lexical lift read the same physical classical cell. -/
private lemma scoped_projection_read
    (store : Store (ScopedCtx caller noQuantum m ell (width + 1))) {shape : CShape}
    (ref : CInputRef (Ctx caller noQuantum m ell (width + 1)) shape) :
    (scopedProjection caller noQuantum m ell (width + 1) store).read ref =
      store.read (Inputs.input (width := width + 1) ref) := by
  let placement := (Inputs.extension (ctx := Ctx caller noQuantum m ell (width + 1))
    (width := width + 1)).contextEmbedding
  have actual := placement.contextEmbedding_input_read
    (placement.store store).1 (placement.store store).2 ref
  rw [← Stage.inverse_extension_input caller noQuantum m ell width ref]
  simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using actual.symm

/-- Pop the exact three workspaces that enclose the paid inverse and the second stream. -/
private def closeInverseStore (store : Store (ScopedCtx caller noQuantum m ell width)) :
    Store (Ctx caller noQuantum m ell width) :=
  let ctx := Ctx caller noQuantum m ell width
  let wordCtx := Inputs.WordCtx ctx width
  let invCtx := Inputs.InvCtx ctx width
  Store.popWorkspace ctx.canonicalFreshKey (.unsignedWord width) ctx.canonicalFreshKey_fresh
    (Store.popWorkspace wordCtx.canonicalFreshKey (.unsignedWord width)
      wordCtx.canonicalFreshKey_fresh
      (Store.popWorkspace invCtx.canonicalFreshKey .bit invCtx.canonicalFreshKey_fresh store))

/-- The three literal workspace exits implement exactly the outer Store projection. -/
private lemma close_inverse_store_eq_projection
    (store : Store (ScopedCtx caller noQuantum m ell (width + 1))) :
    closeInverseStore caller noQuantum m ell (width + 1) store =
      scopedProjection caller noQuantum m ell (width + 1) store := by
  apply Store.store_eq_of_storage_reads
  intro shape ref
  rw [scoped_projection_read]
  unfold closeInverseStore Inputs.input Prepared.under Row.underWeight
  rw [Store.read_popWorkspace_underWorkspace, Store.read_popWorkspace_underWorkspace,
    Store.read_popWorkspace_underWorkspace]

private abbrev inverseProduced (target : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment)
    (before : Store (Ctx caller noQuantum m ell width) × model.HiddenState) :=
  Inputs.record (Stream.input caller noQuantum m ell width target)
    (Stream.input caller noQuantum m ell width modulus) environment
    (Inputs.entered (width := width) before.1, before.2)

/-- The actual paid inverse leaves the complete original outer Store unchanged. -/
private lemma inverse_produced_projection (target : CInputRef caller (.unsignedWord (width + 1)))
    (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)
    (before : Store (Ctx caller noQuantum m ell (width + 1)) × model.HiddenState) :
    scopedProjection caller noQuantum m ell (width + 1)
      (inverseProduced caller noQuantum m ell (width + 1) target modulus
        environment before).1.1 = before.1 := by
  apply Store.store_eq_of_storage_reads
  intro shape ref
  refine (scoped_projection_read caller noQuantum m ell width _ (.storage ref)).trans ?_
  exact (Inputs.record_input_read (Stream.input caller noQuantum m ell (width + 1) target)
    (Stream.input caller noQuantum m ell (width + 1) modulus) environment
    (Inputs.entered (width := width + 1) before.1, before.2) (.storage ref)).trans
      (Inputs.input_entered (width := width + 1) before.1 (.storage ref))

/-- After the inverse scope closes, only the actual second-family outputs have been written. -/
lemma second_actual_store (target : CInputRef caller (.unsignedWord (width + 1)))
    (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment) :
    let stream := secondStreamActual caller noQuantum m ell (width + 1) modulus environment
    let chosen := secondActual caller noQuantum m ell (width + 1) target modulus environment
    letI : Fintype stream.1 := stream.2.1
    letI : Fintype chosen.1 := chosen.2.1
    ∀ before (outcome : stream.1),
      (chosen.2.2.record before (((), outcome) : chosen.1)).1.1 =
        exponentOutputStore caller noQuantum m ell (width + 1) (Fin.natAdd (ell + m))
          ell 0 (by simp) before.1
          (secondTags caller noQuantum m ell (width + 1) modulus environment ell 0
            (by simp) outcome) := by
  dsimp only
  intro before outcome
  let stream := secondStreamActual caller noQuantum m ell (width + 1) modulus environment
  let : Fintype stream.1 := stream.2.1
  let produced := inverseProduced caller noQuantum m ell (width + 1) target modulus
    environment before
  change closeInverseStore caller noQuantum m ell (width + 1)
    (stream.2.2.record produced.1 outcome).1.1 = _
  rw [close_inverse_store_eq_projection caller noQuantum m ell width]
  have written := second_suffix_store caller noQuantum m ell width modulus environment
    ell 0 (by simp) produced.1 outcome
  refine written.trans ?_
  exact congrArg (fun store =>
    exponentOutputStore caller noQuantum m ell (width + 1) (Fin.natAdd (ell + m))
      ell 0 (by simp) store
      (secondTags caller noQuantum m ell (width + 1) modulus environment ell 0
        (by simp) outcome))
    (inverse_produced_projection caller noQuantum m ell width target modulus environment before)

/-- Both original chronological bit tuples, projected from the same complete member outcome. -/
def jointTags (generator target : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment)
    (outcome : (actual caller noQuantum m ell width generator target modulus environment).1) :
    MemberReadouts m ell :=
  (firstTags caller noQuantum m ell width generator modulus environment (ell + m) 0
    (by omega) outcome.1,
   secondTags caller noQuantum m ell width modulus environment ell 0 (by simp) outcome.2.2)

/-- The complete member writes its two disjoint families in their actual chronological order. -/
lemma actual_result_store (generator target : CInputRef caller (.unsignedWord (width + 1)))
    (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment) :
    let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ before outcome, (chosen.2.2.record before outcome).1.1 =
      memberReadoutStore caller noQuantum m ell (width + 1) before.1
        (jointTags caller noQuantum m ell (width + 1) generator target modulus
          environment outcome) := by
  dsimp only
  intro before outcome
  let first := Stream.actual caller noQuantum m ell (width + 1) generator modulus environment
  let second := secondActual caller noQuantum m ell (width + 1) target modulus environment
  let : Fintype first.1 := first.2.1
  let : Fintype second.1 := second.2.1
  let middle := (first.2.2.record before outcome.1).1
  change (second.2.2.record middle (((), outcome.2.2) : second.1)).1.1 = _
  refine (second_actual_store caller noQuantum m ell width target modulus environment middle
    outcome.2.2).trans ?_
  exact congrArg (fun store =>
    exponentOutputStore caller noQuantum m ell (width + 1) (Fin.natAdd (ell + m))
      ell 0 (by simp) store
      (secondTags caller noQuantum m ell (width + 1) modulus environment ell 0
        (by simp) outcome.2.2))
    (first_suffix_store caller noQuantum m ell (width + 1) generator modulus environment
      (ell + m) 0 (by omega) before outcome.1)

/-- The existing full physical read returns the two measured tuples of that same outcome. -/
lemma actual_result_read (generator target : CInputRef caller (.unsignedWord (width + 1)))
    (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment) :
    let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ before outcome,
      (resultRead caller noQuantum m ell (width + 1)).eval
        (chosen.2.2.record before outcome).1.1 =
        memberReadoutValue m ell
          (jointTags caller noQuantum m ell (width + 1) generator target modulus
            environment outcome) := by
  dsimp only
  intro before outcome
  rw [actual_result_store caller noQuantum m ell width generator target modulus environment
    before outcome]
  exact memberReadoutStore_resultRead caller noQuantum m ell (width + 1) before.1 _

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
