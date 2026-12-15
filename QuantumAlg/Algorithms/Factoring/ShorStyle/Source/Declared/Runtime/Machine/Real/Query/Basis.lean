/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Query.Record
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Semantics
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary

/-!
# The selected capacity query in the original binary basis

The complete physical operator uses the capacity placement, and its actual
zero input is the zero column of the same source circuit. The conversion
preserves every target coordinate.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}
    (wires : (layout width).wires = ctx.quantumLayout.wires)

/-- The canonical source binary encoding of each genuine physical basis index. -/
def binaryIndex : ctx.register.Index ≃ (Qubits (2 * width + width)).Index :=
  (basisOfEqualWires (layout width) ctx.quantumLayout wires).symm.trans
    (QuantumSignature.qubitsIndexEquiv (2 * width + width))

/-- The source and actual runtime zero basis labels agree on every wire. -/
lemma binaryIndex_zero : (binaryIndex wires).symm 0 = ctx.quantumLayout.zeroLabel := by
  funext target
  obtain ⟨source, rfl⟩ :=
    (positionsOfEqualWires (layout width) ctx.quantumLayout wires).surjective target
  apply Fin.ext
  refine (basisOfEqualWires_value (layout width) ctx.quantumLayout wires
    ((QuantumSignature.qubitsIndexEquiv (2 * width + width)).symm 0) source).trans ?_
  change (finTwoEquiv.symm
    ((0 : Fin (2 ^ (2 * width + width))).val.testBit source.rev.val)).val = 0
  simp only [Fin.val_zero, Nat.zero_testBit]
  rfl

/-- Complete matrix coordinates of the actual runtime-selected native source operator. -/
lemma operator_binary_entry (base : CInputRef ctx (.unsignedWord width))
    (environment : (model width).Environment) (store : Store ctx)
    (row column : ctx.register.Index) :
    operator wires base environment store row column =
      (DeclaredSource.circuit width (2 * width)
        ((descriptor wires base).readWord store)).binaryMatrix environment.quantum
          (binaryIndex wires row) (binaryIndex wires column) := by
  unfold operator
  rw [unitaryOfEqualWires_matrix, UnitaryCircuit.binaryMatrix_eq_reindex]
  simp only [UnitaryOperator.coe_reindex, Matrix.reindex_apply]
  exact congrArg₂
    (fun left right => (DeclaredSource.circuit width (2 * width)
      ((descriptor wires base).readWord store)).matrix environment.quantum left right)
    (Equiv.symm_apply_apply (QuantumSignature.qubitsIndexEquiv (2 * width + width)) _).symm
    (Equiv.symm_apply_apply (QuantumSignature.qubitsIndexEquiv (2 * width + width)) _).symm

/-- The actual stored-base member's zero column is the declared conditional Born vector. -/
lemma operator_zero_amplitude {N : Nat} (bounds : RegisterBounds N width)
    (base : CInputRef ctx (.unsignedWord width)) (store : Store ctx)
    (row : ctx.register.Index) :
    operator wires base (environment bounds) store row ctx.quantumLayout.zeroLabel =
      (DeclaredSource.evolvedState bounds (2 * width)
        ((descriptor wires base).readWord store)).normalized (binaryIndex wires row) := by
  rw [← binaryIndex_zero wires, operator_binary_entry, Equiv.apply_symm_apply]
  let actual := (DeclaredSource.circuit width (2 * width)
      ((descriptor wires base).readWord store)).binaryMatrix (environment bounds).quantum
  exact (HilbertOperator.applyVec_ket
    (actual : HilbertOperator (Qubits (2 * width + width)))
    0 (binaryIndex wires row)).symm

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery
