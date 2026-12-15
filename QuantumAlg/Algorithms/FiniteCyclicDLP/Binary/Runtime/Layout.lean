/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Input
import all QuantumAlg.Core.Base.Accounting.Context.OwnedLayoutView
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Suffix
import all QuantumAlg.Core.Execution.Context.OwnedLayoutView

/-! # The two physical Fourier slices and the existing group spectator -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

variable (geometry : Geometry)

private abbrev firstLayout : QuantumLayout geometry.phaseWidth :=
  (QuantumSignature.qubits geometry.phaseWidth).canonicalPlacement.layout

private abbrev secondLayout : QuantumLayout geometry.phaseWidth :=
  (firstLayout geometry).relabel (UnitaryCircuit.binarySuffixShift geometry.phaseWidth)

private lemma exponentApart :
    List.Disjoint (firstLayout geometry).identities (secondLayout geometry).identities := by
  apply List.disjoint_left.mpr
  intro port inFirst inSecond
  obtain ⟨left, atLeft⟩ := List.mem_ofFn.mp inFirst
  obtain ⟨right, atRight⟩ := List.mem_ofFn.mp inSecond
  change left.val = port at atLeft
  change geometry.phaseWidth + right.val = port at atRight
  have bound := left.isLt
  omega

private lemma exponentPair :
    QuantumLayout.append (firstLayout geometry) (secondLayout geometry)
      (exponentApart geometry) = geometry.exponentLayout := by
  apply QuantumLayout.eq_of_wire_eq
  funext index
  refine Fin.addCases (fun left => ?_) (fun right => ?_) index
  · simp only [QuantumLayout.append, Fin.append_left]
    rfl
  · simp only [QuantumLayout.append, Fin.append_right]
    simp [firstLayout, secondLayout, Geometry.exponentLayout, QuantumLayout.relabel,
      QuantumWire.relabel, UnitaryCircuit.binarySuffixShift, QuantumSignature.canonicalPlacement,
      QuantumSignature.place, QuantumSignature.qubits, Nat.add_comm]

private def bankSlices : List OwnedLayoutSlice :=
  [⟨⟨3⟩, geometry.phaseWidth, firstLayout geometry⟩,
    ⟨⟨4⟩, geometry.phaseWidth, secondLayout geometry⟩,
    ⟨⟨5⟩, geometry.orderWidth, geometry.workspaceLayout⟩]

private lemma bankSlices_wires :
    ((bankSlices geometry).flatMap fun slice => slice.layout.wires) = geometry.layout.wires := by
  have appended := QuantumLayout.wires_append (firstLayout geometry) (secondLayout geometry)
    (exponentApart geometry)
  have pair := appended.symm.trans (congrArg QuantumLayout.wires (exponentPair geometry))
  calc
    _ = ((firstLayout geometry).wires ++ (secondLayout geometry).wires) ++
        geometry.workspaceLayout.wires := by simp [bankSlices, List.append_assoc]
    _ = geometry.exponentLayout.wires ++ geometry.workspaceLayout.wires :=
      congrArg (fun words => words ++ geometry.workspaceLayout.wires) pair
    _ = geometry.layout.wires :=
      (QuantumLayout.wires_append geometry.exponentLayout geometry.workspaceLayout
        geometry.layout_disjoint).symm

universe u

/-- The public phase capacity fits the full actual scan word, including powers of two. -/
lemma Geometry.ofProblem_bank_fits {G : Type u} [Group G] (source : KnownOrderProblem G) :
    (Geometry.ofProblem source).orderWidth + 1 ≤ (Geometry.ofProblem source).phaseWidth := by
  change Nat.clog 2 source.order + 1 ≤ Nat.clog 2 (12 * source.order)
  apply Nat.succ_le_of_lt
  apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
  by_cases nontrivial : 1 < source.order
  · have below := Nat.pow_pred_clog_lt_self (b := 2) (by decide : 1 < 2) nontrivial
    have positive := Nat.clog_pos (by decide : 1 < 2) nontrivial
    rw [← Nat.succ_pred_eq_of_pos positive, pow_succ]
    omega
  · have orderOne : source.order = 1 := by
      have positive := source.order_pos
      omega
    rw [orderOne]
    decide

variable (G : Type u) [Group G] [Fintype G]

private lemma bankSlices_keys :
    ((([] : List (RuntimeEntry .quantum)) ++ (bankSlices geometry).map OwnedLayoutSlice.entry ++
      (inputContext geometry G).entries).map RuntimeEntry.key).Nodup := by
  change ([⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨2⟩, ⟨1⟩, ⟨0⟩] : List StorageKey).Nodup
  decide

/-- Scope the two original exponent banks without allocating another quantum system. -/
def viewBanks := OwnedLayoutView.ofSlices (bankContext geometry G) []
  (inputContext geometry G).entries ⟨3⟩ geometry.layout rfl (bankSlices geometry)
  (bankSlices_wires geometry) (bankSlices_keys geometry G)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
