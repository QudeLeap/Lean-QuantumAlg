/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Query
import all QuantumAlg.Core.Execution.Trace.Bounds

/-!
# The live footprint of the three-stage physical Shor query

The two native layers and the single stored-base oracle all operate on
the original caller frame. The original space bounds hold for each
syntactic physical path.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}
    (wires : (layout width).wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord width))

/-- Every instruction of the physical query uses the entire unchanged caller frame. -/
lemma code_visited_contexts (path : (code wires base).Path) :
    (code wires base).visitedContexts path = [ctx, ctx, ctx] := rfl

/-- Every physical query path fits the caller's resident allowance. -/
lemma code_resident_le (path : (code wires base).Path) :
    (code wires base).peakResidentSpace path ≤ ctx.residentSpace := by
  apply Circuit.peakResidentSpace_le_of_visited
  intro visited present
  rw [code_visited_contexts] at present
  have same : visited = ctx := by simpa using present
  subst visited
  exact le_rfl

/-- Every physical query path fits the caller's auxiliary allowance. -/
lemma code_auxiliary_le (path : (code wires base).Path) :
    (code wires base).peakAuxiliarySpace path ≤ ctx.auxiliarySpace := by
  apply Circuit.peakAuxiliarySpace_le_of_visited
  intro visited present
  rw [code_visited_contexts] at present
  have same : visited = ctx := by simpa using present
  subst visited
  exact le_rfl

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery
