/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.QFT.Source
import all QuantumAlg.Primitives.QFT.Source
import all QuantumAlg.Primitives.QFT.Primitive
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement.Entries
import all QuantumAlg.Core.Base.Layout.Quantum.Selection
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Exact matrix entries of the recursive native QFT tail

The tail uses the original successor positions. Its complete operator acts
on those coordinates and preserves the leading qubit, including coherences.
-/

namespace QuantumAlg.QuantumFourierTransform.Source

noncomputable section

open QFTPrimitive (layout)

private lemma tail_complement (n : Nat) (row column : (layout (n + 1)).Basis) :
    (layout (n + 1)).restrictComplementBasis
        (Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩) row =
      (layout (n + 1)).restrictComplementBasis
        (Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩) column ↔ row 0 = column 0 := by
  have zeroOutside : (0 : Fin (n + 1)) ∈
      (Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩)ᶜ := by
    simp
  constructor
  · intro same
    exact congrFun same ⟨0, zeroOutside⟩
  · intro same
    funext index
    have isZero : index.val = 0 := by
      have outside := Finset.mem_compl.mp index.property
      rcases index with ⟨position, member⟩
      cases position using Fin.cases with
      | zero => rfl
      | succ position =>
          exact False.elim (outside (Finset.mem_map.mpr
            ⟨position, Finset.mem_univ _, rfl⟩))
    change row index.val = column index.val
    rw [isZero]
    exact same

/-- Placing the recursive word leaves precisely the leading coordinate untouched. -/
public lemma qftSource_tail_matrix_entry (oracles : OracleModel) (n : Nat)
    (body : UnitaryCircuit FourierGate.model oracles (layout n))
    (row column : (layout (n + 1)).Basis)
    (environment : oracles.Interpretation) :
    ((tailLayer oracles n body).matrix environment) row column =
      (body.matrix environment) (fun index => row index.succ) (fun index => column index.succ) *
        (if row 0 = column 0 then 1 else 0) := by
  classical
  have placed := UnitaryCircuit.placeAt_matrix (layout n) (layout (n + 1))
    ⟨Fin.succ, Fin.succ_injective n⟩ (fun _ => rfl) body environment
  refine (congrArg (fun operator : UnitaryOperator (layout (n + 1)).register =>
    operator row column) placed).trans ?_
  refine (UnitaryCircuit.operatorAt_entry (layout n) (layout (n + 1))
    ⟨Fin.succ, Fin.succ_injective n⟩ (fun _ => rfl) (body.matrix environment) row column).trans ?_
  change (body.matrix environment) (fun index => row index.succ) (fun index => column index.succ) *
    (if (layout (n + 1)).restrictComplementBasis
        (Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩) row =
      (layout (n + 1)).restrictComplementBasis
        (Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩) column then 1 else 0) = _
  by_cases same : row 0 = column 0
  · rw [ite_eq_left ((tail_complement n row column).mpr same), ite_eq_left same]
  · rw [ite_eq_right (fun equal => same ((tail_complement n row column).mp equal)),
      ite_eq_right same]

/-- In leading-bit and tail coordinates, the placed word is identity tensor its original matrix. -/
public lemma qftSource_tail_matrix_cons (oracles : OracleModel) (n : Nat)
    (body : UnitaryCircuit FourierGate.model oracles (layout n))
    (rowHead columnHead : Fin 2) (rowTail columnTail : Fin n → Fin 2)
    (environment : oracles.Interpretation) :
    ((tailLayer oracles n body).matrix environment) (Fin.cons rowHead rowTail) (Fin.cons
      columnHead columnTail) =
      (body.matrix environment) rowTail columnTail * (if rowHead = columnHead then 1 else 0) := by
  exact qftSource_tail_matrix_entry (environment := environment) oracles n body _ _

end

end QuantumAlg.QuantumFourierTransform.Source
