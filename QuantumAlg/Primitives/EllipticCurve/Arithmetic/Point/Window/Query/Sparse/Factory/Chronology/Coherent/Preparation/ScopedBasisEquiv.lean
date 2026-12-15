/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.ScopeBasis
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control

/-! # Native operator transport agrees with the wire-coordinate transport through both scopes -/

namespace QuantumAlg.Execution.ClassicalWorkspace.AllocationSource

open QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call

noncomputable section

private lemma same_layout_keeps_basis {count : Nat} (layout : QuantumLayout count)
    (basis : layout.Basis) : basisOfEqualWires layout layout rfl basis = basis := by
  funext wire
  apply Fin.ext
  exact basisOfEqualWires_value layout layout rfl basis wire

private def two_workspace_wire_basis {ctx : RuntimeCtx .quantum}
    (Reference : Register) (first last : List CShape) :=
  let table := (terminalFrameFrom (Transport.id ctx) rfl first).1
  let feedback := (terminalFrameFrom (Transport.id table) rfl last).1
  let ordered := (terminal_workspace_layout_wires (Transport.id ctx) rfl first).trans
    (terminal_workspace_layout_wires (Transport.id table) rfl last)
  (basisOfEqualWires ctx.quantumLayout feedback.quantumLayout ordered).prodCongr
    (Equiv.refl Reference.Index)

private lemma same_wire_workspace_basis
    (services : ClassicalOracleModel) {ctx : RuntimeCtx .quantum}
    (Reference : Register) (first last : List CShape)
    (basis : (ctx.register.prod Reference).Index) :
    let table := (terminalFrameFrom (Transport.id ctx) rfl first).1
    let feedback := (terminalFrameFrom (Transport.id table) rfl last).1
    ∀ scope : ctx.register.prod Reference = feedback.register.prod Reference,
      cast (congrArg Register.Index scope) basis =
        two_workspace_wire_basis Reference first last basis := by
  intro table feedback scope
  let outerMove := terminal_workspace_layout_wires (Transport.id ctx) rfl first
  let innerMove := terminal_workspace_layout_wires (Transport.id table) rfl last
  let ordered := outerMove.trans innerMove
  have lifted := two_workspace_basis_lifts ctx.quantumLayout Reference first last rfl ordered
    basis.1 basis.2
  have initial : (basisOfEqualWires ctx.quantumLayout ctx.quantumLayout rfl basis.1,
      basis.2) = basis := Prod.ext (same_layout_keeps_basis ctx.quantumLayout basis.1) rfl
  let firstBasis := terminalWorkspaceBasis (Transport.id ctx) rfl Reference first
  let lastBasis := terminalWorkspaceBasis (Transport.id table) rfl Reference last
  let move := two_scope_basis_cast
    (model := Control.model services)
    Reference first last basis scope
  exact move.trans ((congrArg (lastBasis ∘ firstBasis) initial).symm.trans lifted)

end

end QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
