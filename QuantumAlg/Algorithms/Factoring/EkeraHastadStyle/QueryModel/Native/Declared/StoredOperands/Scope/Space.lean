/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Stage.Accounting
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Space

/-! # Live classical storage of the actual paid group-oracle operand scope -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Execution.ClassicalWorkspace ClassicalRoutines

noncomputable section

/-- Four actual operand cells and the largest simultaneous native multiplication scope. -/
def observationScratchSpace (N : Nat) : SpacePool .quantum :=
  SpacePool.ofShape (.bits (12 * arithmeticBits N + 3))

private lemma scratchSpace_eq (N : Nat) :
    ((operandShapes N).map SpacePool.ofShape).sum +
      Modular.NativePower.powerSpace .quantum (arithmeticBits N) = observationScratchSpace N := by
  ext axis
  cases axis <;>
    simp only [operandShapes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      observationScratchSpace, Modular.NativePower.powerSpace, SpacePool.ofShape,
      Pi.add_apply, Pi.zero_apply, CShape.bitWidth] <;> omega

variable {ctx : RuntimeCtx .quantum} {N : Nat}
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef ctx (ParameterShape N))

private lemma paidSetup_resident_le (cells : StoredTarget.Cells ctx N)
    (path : (StoredTarget.setupForOracle (paidOracle N) modulus parameter cells).Path) :
    (StoredTarget.setupForOracle (paidOracle N) modulus parameter cells).peakResidentSpace path ≤
      Modular.NativePower.powerSpace .quantum (arithmeticBits N) + ctx.residentSpace := by
  have native := Modular.NativePower.Runtime.into_resident_le (model := model N) modulus
    (.storage cells.encodedGenerator.toCStorageRef) (.storage cells.exponent.toCStorageRef)
    cells.target path.2.2.2.2
  have existing : ctx.residentSpace ≤
      Modular.NativePower.powerSpace .quantum (arithmeticBits N) + ctx.residentSpace :=
    le_add_of_nonneg_left zero_le
  have nativeBound := native.trans_eq (add_comm _ _)
  unfold StoredTarget.setupForOracle Modular.NativePower.Target.code
  exact SpacePool.max_le existing
    (SpacePool.max_le existing (SpacePool.max_le existing (SpacePool.max_le existing nativeBound)))

private lemma paidStage_resident_le (cells : StoredTarget.Cells ctx N)
    (path : (paidStage wires modulus parameter cells).Path) :
    (paidStage wires modulus parameter cells).peakResidentSpace path ≤
      Modular.NativePower.powerSpace .quantum (arithmeticBits N) + ctx.residentSpace := by
  let setup := StoredTarget.setupForOracle (paidOracle N) modulus parameter cells
  let query := invoke wires (actualGenerator cells) (actualTarget cells)
  have called : query.peakResidentSpace path.1.2.2 = ctx.residentSpace :=
    SpacePool.max_zero _
  have newScratch := paidSetup_resident_le modulus parameter cells path.1.2.1
  have existing : ctx.residentSpace ≤
      Modular.NativePower.powerSpace .quantum (arithmeticBits N) + ctx.residentSpace :=
    le_add_of_nonneg_left zero_le
  let prep : Circuit (model N) ctx ctx := .unitary (preparationWord wires)
  let readout : Circuit (model N) ctx ctx := .unitary (readoutWord wires)
  let paid := setup.seq query
  have prefixed : prep.peakResidentSpace path.1.1 = ctx.residentSpace := SpacePool.max_zero _
  have measured : readout.peakResidentSpace path.2 = ctx.residentSpace := SpacePool.max_zero _
  have queried := (Circuit.peakResidentSpace_seq setup query path.1.2).le.trans
    (SpacePool.max_le newScratch (called.trans_le existing))
  have begun := (Circuit.peakResidentSpace_seq prep paid path.1).le.trans
    (SpacePool.max_le (prefixed.trans_le existing) queried)
  exact (Circuit.peakResidentSpace_seq (prep.seq paid) readout path).le.trans
    (SpacePool.max_le begun (measured.trans_le existing))

/-- Every actual lexical resident peak includes precisely the reserved native scratch roles. -/
lemma scopedStage_resident_le (path : (scopedStage wires modulus parameter).Path) :
    (scopedStage wires modulus parameter).peakResidentSpace path ≤
      observationScratchSpace N + ctx.residentSpace := by
  have bound := withCellsWithQuantumWiresFrom_resident_le (model := model N)
    (Transport.id ctx) rfl (operandShapes N)
    (fun cells _ lift _ same _ => scopedBody wires modulus parameter cells lift same)
    (Modular.NativePower.powerSpace .quantum (arithmeticBits N))
    (fun cells _ lift _ same _ =>
      paidStage_resident_le (wires.trans (quantumLayout_wires_of_quantumWires same))
        (lift.liftInput modulus) (lift.liftInput parameter) (targetCells cells)) path
  rwa [scratchSpace_eq N] at bound

private lemma paidSetup_auxiliary_le (cells : StoredTarget.Cells ctx N)
    (path : (StoredTarget.setupForOracle (paidOracle N) modulus parameter cells).Path) :
    (StoredTarget.setupForOracle (paidOracle N) modulus parameter cells).peakAuxiliarySpace path ≤
      Modular.NativePower.powerSpace .quantum (arithmeticBits N) + ctx.auxiliarySpace := by
  have native := Modular.NativePower.Runtime.into_auxiliary_le (model := model N) modulus
    (.storage cells.encodedGenerator.toCStorageRef) (.storage cells.exponent.toCStorageRef)
    cells.target path.2.2.2.2
  have existing : ctx.auxiliarySpace ≤
      Modular.NativePower.powerSpace .quantum (arithmeticBits N) + ctx.auxiliarySpace :=
    le_add_of_nonneg_left zero_le
  have nativeBound := native.trans_eq (add_comm _ _)
  unfold StoredTarget.setupForOracle Modular.NativePower.Target.code
  exact SpacePool.max_le existing
    (SpacePool.max_le existing (SpacePool.max_le existing (SpacePool.max_le existing nativeBound)))

private lemma paidStage_auxiliary_le (cells : StoredTarget.Cells ctx N)
    (path : (paidStage wires modulus parameter cells).Path) :
    (paidStage wires modulus parameter cells).peakAuxiliarySpace path ≤
      Modular.NativePower.powerSpace .quantum (arithmeticBits N) + ctx.auxiliarySpace := by
  let setup := StoredTarget.setupForOracle (paidOracle N) modulus parameter cells
  let query := invoke wires (actualGenerator cells) (actualTarget cells)
  have called : query.peakAuxiliarySpace path.1.2.2 = ctx.auxiliarySpace :=
    SpacePool.max_zero _
  have newScratch := paidSetup_auxiliary_le modulus parameter cells path.1.2.1
  have existing : ctx.auxiliarySpace ≤
      Modular.NativePower.powerSpace .quantum (arithmeticBits N) + ctx.auxiliarySpace :=
    le_add_of_nonneg_left zero_le
  let prep : Circuit (model N) ctx ctx := .unitary (preparationWord wires)
  let readout : Circuit (model N) ctx ctx := .unitary (readoutWord wires)
  let paid := setup.seq query
  have prefixed : prep.peakAuxiliarySpace path.1.1 = ctx.auxiliarySpace := SpacePool.max_zero _
  have measured : readout.peakAuxiliarySpace path.2 = ctx.auxiliarySpace := SpacePool.max_zero _
  have queried := (Circuit.peakAuxiliarySpace_seq setup query path.1.2).le.trans
    (SpacePool.max_le newScratch (called.trans_le existing))
  have begun := (Circuit.peakAuxiliarySpace_seq prep paid path.1).le.trans
    (SpacePool.max_le (prefixed.trans_le existing) queried)
  exact (Circuit.peakAuxiliarySpace_seq (prep.seq paid) readout path).le.trans
    (SpacePool.max_le begun (measured.trans_le existing))

/-- Every actual lexical auxiliary peak includes precisely the reserved native scratch roles. -/
lemma scopedStage_auxiliary_le (path : (scopedStage wires modulus parameter).Path) :
    (scopedStage wires modulus parameter).peakAuxiliarySpace path ≤
      observationScratchSpace N + ctx.auxiliarySpace := by
  have bound := withCellsWithQuantumWiresFrom_auxiliary_le (model := model N)
    (Transport.id ctx) rfl (operandShapes N)
    (fun cells _ lift _ same _ => scopedBody wires modulus parameter cells lift same)
    (Modular.NativePower.powerSpace .quantum (arithmeticBits N))
    (fun cells _ lift _ same _ =>
      paidStage_auxiliary_le (wires.trans (quantumLayout_wires_of_quantumWires same))
        (lift.liftInput modulus) (lift.liftInput parameter) (targetCells cells)) path
  rwa [scratchSpace_eq N] at bound

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
