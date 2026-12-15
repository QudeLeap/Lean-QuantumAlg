/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Layout

/-! # The declared physical bank's original zero basis label -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime

noncomputable section

private lemma bornLayoutWires {ctx : RuntimeCtx .quantum} (N : Nat)
    (sameWires : ctx.quantumWires = (layout N).wires) :
    (layout N).wires = ctx.quantumLayout.wires :=
  (ctx.quantumLayout_wires.trans sameWires).symm

/-- The physical zero has precisely the source binary zero label. -/
lemma basis_zero {ctx : RuntimeCtx .quantum} (N : Nat)
    (sameWires : ctx.quantumWires = (layout N).wires) :
    (basisEquiv N sameWires).symm 0 = ctx.quantumLayout.zeroLabel := by
  funext target
  obtain ⟨source, rfl⟩ := (wireEquiv N sameWires).surjective target
  apply Fin.ext
  have corresponding := Execution.basisOfEqualWires_value (layout N)
    ctx.quantumLayout (bornLayoutWires N sameWires)
    ((QuantumSignature.qubitsIndexEquiv (bankQubits N)).symm 0) source
  refine corresponding.trans ?_
  change (finTwoEquiv.symm
    ((0 : Fin (2 ^ bankQubits N)).val.testBit source.rev.val)).val = 0
  simp only [Fin.val_zero, Nat.zero_testBit]
  rfl

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime
