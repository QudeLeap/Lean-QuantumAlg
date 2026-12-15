/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.WorkspaceRecord
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Workspace.Record

/-! # The actual classical scope cast agrees with the ordered physical basis transport -/

namespace QuantumAlg.Execution.ClassicalWorkspace.AllocationSource

noncomputable section

private lemma cast_scope_basis_comp {R S T : Register} (first : R = S) (last : S = T)
    (basis : R.Index) :
    cast (congrArg Register.Index (first.trans last)) basis =
      cast (congrArg Register.Index last) (cast (congrArg Register.Index first) basis) := by
  cases first
  cases last
  rfl

private lemma terminal_scope_basis_cast {model : ExecutionModel} {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (ordered : outer.quantumWires = ctx.quantumWires)
    (Reference : Register) (basis : (ctx.register.prod Reference).Index) (shapes : List CShape) :
    cast (congrArg Register.Index (congrArg (·.prod Reference)
      (terminalScopeRegister (model := model) transport ordered shapes).symm)) basis =
      terminalWorkspaceBasis transport ordered Reference shapes basis := by
  induction shapes with
  | nil => rfl
  | cons shape rest tail => exact tail

private lemma two_scope_basis_cast {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (Reference : Register) (first last : List CShape) (basis : (ctx.register.prod
      Reference).Index) :
    let middle := (terminalFrameFrom (Transport.id ctx) rfl first).1
    let inner := (terminalFrameFrom (Transport.id middle) rfl last).1
    ∀ scope : ctx.register.prod Reference = inner.register.prod Reference,
      cast (congrArg Register.Index scope) basis =
        terminalWorkspaceBasis (Transport.id middle) rfl Reference last
          (terminalWorkspaceBasis (Transport.id ctx) rfl Reference first basis) := by
  intro middle inner scope
  let left : ctx.register.prod Reference = middle.register.prod Reference :=
    congrArg (·.prod Reference)
      (terminalScopeRegister (model := model) (Transport.id ctx) rfl first).symm
  let right : middle.register.prod Reference = inner.register.prod Reference :=
    congrArg (·.prod Reference)
      (terminalScopeRegister (model := model) (Transport.id middle) rfl last).symm
  have firstMove := terminal_scope_basis_cast (model := model) (Transport.id ctx) rfl
    Reference basis first
  have lastMove := terminal_scope_basis_cast (model := model) (Transport.id middle) rfl Reference
    (terminalWorkspaceBasis (Transport.id ctx) rfl Reference first basis) last
  exact (cast_scope_basis_comp left right basis).trans
    ((congrArg (cast (congrArg Register.Index right)) firstMove).trans lastMove)

end

end QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
