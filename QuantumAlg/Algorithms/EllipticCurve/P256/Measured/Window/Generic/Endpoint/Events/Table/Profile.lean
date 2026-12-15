/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Table.Basis
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Resources.Events
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # Finite native coefficients for the two original physical table widths -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger

open Execution ClassicalAlgorithms.Modular
open QuantumAlg.ClassicalRoutines
open QuantumAlg.ClassicalRoutines.EllipticCurve
open scoped BigOperators

noncomputable section

private def componentPool (width length : Nat) : Fin 6 → ResourcePool ClosedModel :=
  ![ResourcePool.ofList (Field.Native.Shared.addTrace ClosedModel width),
    ResourcePool.ofList (Field.Native.Shared.subTrace ClosedModel width),
    Modular.NativePower.multiplyEnvelope ClosedModel width,
    WindowTables.Accounting.rowWriteEnvelope ClosedModel width length,
    Field.Native.Shared.finiteCoefficientEnvelope ClosedModel width,
    ResourcePool.singleton (.classicalOperation
      (BitWord.selectedCoordinate (execution := ClosedModel) (.wordResize width width)))]

private def interpretCounts (width length : Nat) :
    (Fin 6 → Nat) →+ ResourcePool ClosedModel where
  toFun counts := ∑ component, counts component • componentPool width length component
  map_zero' := by simp
  map_add' := by intro left right; simp [add_nsmul, Finset.sum_add_distrib]

private lemma interpretCounts_apply (width length : Nat) (counts : Fin 6 → Nat) :
    interpretCounts width length counts =
      ∑ component, counts component • componentPool width length component :=
  rfl

private def layerCounts (level : Nat) : Fin 6 → Nat :=
  let rows := 2 ^ level - 1
  if level = 0 then ![0, 0, 0, 2, 0, 0] else
    ![5, 3 + 6 * rows, 4 + 6 * rows, 2 + 5 * rows, 2, 1]

private def finalCounts (rows : Nat) : Fin 6 → Nat :=
  ![7 * rows, 3 * rows, 5 * rows, 5 + 8 * rows,
    if rows = 0 then 0 else 1, if rows = 0 then 0 else 1]

private lemma positive_rows {level : Nat} (nonzero : level ≠ 0) : 2 ^ level - 1 ≠ 0 := by
  obtain ⟨smaller, rfl⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
  have positive : 0 < (2 : Nat) ^ smaller := pow_pos (by decide) _
  rw [pow_succ]
  omega

private lemma layer_counts_eq {width : Nat} (length : Nat) (spec : ModulusSpec width)
    (level : Nat) :
    WindowTables.TableFrame.layerEnvelope ClosedModel length spec level =
      interpretCounts width length (layerCounts level) := by
  by_cases initial : level = 0
  · subst level
    simp [WindowTables.TableFrame.layerEnvelope, WindowTables.TableFrame.seedEnvelope,
      WindowTables.BatchFrame.envelope, interpretCounts, layerCounts, componentPool,
      Fin.sum_univ_succ]
  · have active := positive_rows initial
    simp only [WindowTables.TableFrame.layerEnvelope, WindowTables.TableFrame.seedEnvelope,
      ite_eq_right initial, WindowTables.BatchFrame.envelope, ite_eq_right active,
      WindowTables.TableFrame.denominatorEnvelope, WindowTables.BatchFrame.forwardEnvelope,
      WindowTables.BatchFrame.reverseEnvelope, WindowTables.TableFrame.extensionEnvelope,
      WindowTables.TableFrame.extensionSlotEnvelope, original_doubleEnvelope_eq,
      doubleNativeEnvelope, sumDoubles, Field.Native.Shared.sharedCoefficientEnvelope_eq_finite,
      interpretCounts_apply, layerCounts, componentPool,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      one_nsmul, add_zero, add_nsmul, nsmul_add]
    module

private def finalEnvelope (model : ExecutionModel) [BitWord.Selected model] {width : Nat}
    (length rows : Nat) (spec : ModulusSpec width) : ResourcePool model :=
  rows • WindowTables.TableFrame.tangentEnvelope model width length +
    (WindowTables.BatchFrame.envelope model length spec rows +
      (rows • WindowTables.TableFrame.finishEnvelope model width length +
        5 • WindowTables.Accounting.rowWriteEnvelope model width length))

private lemma final_counts_eq {width : Nat} (length rows : Nat)
    (spec : ModulusSpec width) :
    finalEnvelope ClosedModel length rows spec =
      interpretCounts width length (finalCounts rows) := by
  by_cases empty : rows = 0
  · subst rows
    simp [finalEnvelope, WindowTables.BatchFrame.envelope, interpretCounts, finalCounts,
      componentPool, Fin.sum_univ_succ]
  · simp only [finalEnvelope, WindowTables.BatchFrame.envelope, ite_eq_right empty,
      WindowTables.BatchFrame.forwardEnvelope, WindowTables.BatchFrame.reverseEnvelope,
      WindowTables.TableFrame.tangentEnvelope, WindowTables.TableFrame.tangentSlotEnvelope,
      WindowTables.TableFrame.finishEnvelope, WindowTables.TableFrame.finishSlotEnvelope,
      Field.Native.Shared.sharedCoefficientEnvelope_eq_finite, interpretCounts_apply, finalCounts,
      componentPool, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, one_nsmul, add_zero,
      add_nsmul, nsmul_add]
    module

private def tableCounts (window : Nat) : Fin 6 → Nat :=
  (∑ level : Fin window, layerCounts level.val) + finalCounts (2 ^ window - 1)

private lemma original_envelope_eq {width : Nat} (window : Nat) (spec : ModulusSpec width) :
    WindowTables.TableFrame.envelope ClosedModel window spec =
      interpretCounts width (2 ^ window) (tableCounts window) := by
  change (∑ level : Fin window,
      WindowTables.TableFrame.layerEnvelope ClosedModel (2 ^ window) spec level.val) +
    finalEnvelope ClosedModel (2 ^ window) (2 ^ window - 1) spec = _
  simp only [tableCounts, layer_counts_eq, final_counts_eq, map_add, map_sum]

private def fullTableProfile : Fin 6 → Nat := ![458820, 589764, 720849, 851912, 31, 16]

private def tailTableProfile : Fin 6 → Nat := ![120, 120, 153, 188, 7, 4]

private lemma fullTableCounts : tableCounts 16 = fullTableProfile := by
  funext component
  fin_cases component <;> decide +kernel

private lemma tailTableCounts : tableCounts 4 = tailTableProfile := by
  funext component
  fin_cases component <;> decide +kernel

/-- The native entries of the original 65,536-slot full table. -/
def fullTableAllowance : ResourcePool ClosedModel := interpretCounts 256 65536 fullTableProfile

/-- The native entries of the original sixteen-slot tail table. -/
def tailTableAllowance : ResourcePool ClosedModel := interpretCounts 256 16 tailTableProfile

/-- The actual full-width table receives the exact finite native component multiplicities. -/
lemma originalFullTableEvents (spec : ModulusSpec 256) :
    WindowTables.TableFrame.envelope ClosedModel 16 spec = fullTableAllowance := by
  have slots : (2 : Nat) ^ 16 = 65536 := by decide
  simp only [original_envelope_eq, fullTableCounts, fullTableAllowance, slots]

/-- The actual tail-width table retains the same native coordinates at its smaller extent. -/
lemma originalTailTableEvents (spec : ModulusSpec 256) :
    WindowTables.TableFrame.envelope ClosedModel 4 spec = tailTableAllowance := by
  have slots : (2 : Nat) ^ 4 = 16 := by decide
  simp only [original_envelope_eq, tailTableCounts, tailTableAllowance, slots]

end

end QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger
