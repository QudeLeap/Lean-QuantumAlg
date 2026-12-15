/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Scope
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope.Space
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Space
import all QuantumAlg.Core.Execution.Trace.Bounds

/-! # Additional classical peak of the actual original-width compatibility stage -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Execution.ClassicalWorkspace ClassicalRoutines

noncomputable section

/-- Live modulus, quotient-remainder and normalized generator workspaces plus native power. -/
def normalizedStageScratch (N : Nat) : SpacePool .quantum :=
  SpacePool.ofShape (.bits (14 * arithmeticBits N + 2 * modulusBits N + 5))

private lemma normalizationSpace (N : Nat) :
    ((normalizationShapes N).map SpacePool.ofShape).sum + observationScratchSpace N =
      normalizedStageScratch N := by
  ext axis
  cases axis <;>
    simp only [normalizationShapes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      observationScratchSpace, normalizedStageScratch, SpacePool.ofShape, Pi.add_apply,
      Pi.zero_apply, CShape.bitWidth] <;> omega

private lemma normalizationBody_resident_le {ctx : RuntimeCtx .quantum} {N : Nat}
    (cells : Cells ctx (normalizationShapes N))
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (parameter : CInputRef ctx (ParameterShape N))
    (path : (normalizedStageBody cells wires parameter).Path) :
    (normalizedStageBody cells wires parameter).peakResidentSpace path ≤
      observationScratchSpace N + ctx.residentSpace := by
  let first := ConstantWord.circuit (model := model N) (modulusCell cells) N
  let middle := normalizeGenerator (model := model N) (.first parameter)
    (modulusInput cells) (divisionCell cells) (generatorCell cells)
  let last := scopedStage wires (modulusInput cells) (normalizedInput cells parameter)
  have loading := ConstantWord.constantWord_resident_le (model := model N)
    (modulusCell cells) N path.1
  have reduction : middle.peakResidentSpace path.2.1 ≤ ctx.residentSpace := by
    apply Circuit.peakResidentSpace_le_of_visited
    intro frame present
    change frame ∈ [ctx, ctx] at present
    have equal : frame = ctx := by simpa only [List.mem_cons, List.not_mem_nil, or_false,
      or_self] using present
    exact equal ▸ le_rfl
  have current : ctx.residentSpace ≤ observationScratchSpace N + ctx.residentSpace :=
    le_add_of_nonneg_left zero_le
  have tail := (Circuit.peakResidentSpace_seq middle last path.2).le.trans
    (SpacePool.max_le (reduction.trans current)
      (scopedStage_resident_le wires (modulusInput cells) (normalizedInput cells parameter)
        path.2.2))
  exact (Circuit.peakResidentSpace_seq first (middle.seq last) path).le.trans
    (SpacePool.max_le (loading.trans current) tail)

private lemma normalizationBody_auxiliary_le {ctx : RuntimeCtx .quantum} {N : Nat}
    (cells : Cells ctx (normalizationShapes N))
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (parameter : CInputRef ctx (ParameterShape N))
    (path : (normalizedStageBody cells wires parameter).Path) :
    (normalizedStageBody cells wires parameter).peakAuxiliarySpace path ≤
      observationScratchSpace N + ctx.auxiliarySpace := by
  let first := ConstantWord.circuit (model := model N) (modulusCell cells) N
  let middle := normalizeGenerator (model := model N) (.first parameter)
    (modulusInput cells) (divisionCell cells) (generatorCell cells)
  let last := scopedStage wires (modulusInput cells) (normalizedInput cells parameter)
  have loading := ConstantWord.constantWord_auxiliary_le (model := model N)
    (modulusCell cells) N path.1
  have reduction : middle.peakAuxiliarySpace path.2.1 ≤ ctx.auxiliarySpace := by
    apply Circuit.peakAuxiliarySpace_le_of_visited
    intro frame present
    change frame ∈ [ctx, ctx] at present
    have equal : frame = ctx := by simpa only [List.mem_cons, List.not_mem_nil, or_false,
      or_self] using present
    exact equal ▸ le_rfl
  have current : ctx.auxiliarySpace ≤ observationScratchSpace N + ctx.auxiliarySpace :=
    le_add_of_nonneg_left zero_le
  have tail := (Circuit.peakAuxiliarySpace_seq middle last path.2).le.trans
    (SpacePool.max_le (reduction.trans current)
      (scopedStage_auxiliary_le wires (modulusInput cells) (normalizedInput cells parameter)
        path.2.2))
  exact (Circuit.peakAuxiliarySpace_seq first (middle.seq last) path).le.trans
    (SpacePool.max_le (loading.trans current) tail)

/-- The actual complete resident and auxiliary peaks charge every simultaneous classical cell. -/
lemma normalizedStage_space_le {ctx : RuntimeCtx .quantum} {N : Nat}
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (parameter : CInputRef ctx (ParameterShape N)) (path : (normalizedStage wires parameter).Path) :
    (normalizedStage wires parameter).peakResidentSpace path ≤
        normalizedStageScratch N + ctx.residentSpace ∧
      (normalizedStage wires parameter).peakAuxiliarySpace path ≤
        normalizedStageScratch N + ctx.auxiliarySpace := by
  let actual := fun {inner : RuntimeCtx .quantum}
    (cells : Cells inner (normalizationShapes N)) (_ : cells.Distinct)
    (lift : Transport ctx inner) (_ : cells.TransportSeparated lift)
    (same : ctx.quantumWires = inner.quantumWires) (_ : WorkspacePrefix ctx inner) =>
      normalizedStageBody cells
        (wires.trans (quantumLayout_wires_of_quantumWires same)) (lift.liftInput parameter)
  have resident := withCellsWithQuantumWiresFrom_resident_le (model := model N)
    (Transport.id ctx) rfl (normalizationShapes N) actual (observationScratchSpace N)
    (fun cells _ lift _ same _ => normalizationBody_resident_le cells
      (wires.trans (quantumLayout_wires_of_quantumWires same)) (lift.liftInput parameter)) path
  have auxiliary := withCellsWithQuantumWiresFrom_auxiliary_le (model := model N)
    (Transport.id ctx) rfl (normalizationShapes N) actual (observationScratchSpace N)
    (fun cells _ lift _ same _ => normalizationBody_auxiliary_le cells
      (wires.trans (quantumLayout_wires_of_quantumWires same)) (lift.liftInput parameter)) path
  exact ⟨resident.trans_eq (by rw [normalizationSpace]),
    auxiliary.trans_eq (by rw [normalizationSpace])⟩

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
