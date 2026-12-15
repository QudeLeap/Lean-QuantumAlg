/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.TTK.Placement.Resources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.LowShift.Increment
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.SignQuotient
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Address.Preparation
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Address.Addition
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Address.PrefixAddition
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Address.Phase
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Selection.Scan.Resources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Selection
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Full
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Resources.Empty
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting.QuantumTime

/-! # Event counts for address preparation and selection at arbitrary widths -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.AddressPreparation

noncomputable section

open EncodedBit NumberTheory.SharedEEA

private lemma copy_counts (width : Nat) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
        (AddressCopy.program width).eventCost = 0 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
        (AddressCopy.program width).eventCost = ScanMetadata.addressWidth width ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
        (AddressCopy.program width).eventCost = 0 := by
  have pool : (AddressCopy.program width).eventCost =
      ResourcePool.ofList (List.replicate (ScanMetadata.addressWidth width)
        (.gate .cnot : Resource.Event (.quantum AlgorithmGate.model .empty))) :=
    (UnitaryCircuit.ofList_eventTrace_eq_eventCost _).symm.trans
      (congrArg ResourcePool.ofList (AddressCopy.program_eventTrace width))
  simp [pool, ResourcePool.count_ofList, List.count_replicate, beq_iff_eq]

private lemma addition_pool (width : Nat) :
    (AddressAddition.program width).eventCost =
      (Addition.TTK.lowRippleProgram (ScanMetadata.addressWidth width)).eventCost := by
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost, AddressAddition.program_eventTrace,
    UnitaryCircuit.ofList_eventTrace_eq_eventCost, Addition.TTK.ttkParallelLowRipple_eventCost]

private lemma prefix_pool (width : Nat) :
    (PrefixAddition.program width).eventCost =
      (Addition.TTK.lowRippleProgram (ScanMetadata.addressWidth width)).eventCost :=
  (PrefixAddition.placement width).program_eventCost

private lemma phase_counts (width : Nat) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
        (AddressPhase.program width).eventCost = 0 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
        (AddressPhase.program width).eventCost = 1 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
        (AddressPhase.program width).eventCost = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [AddressPhase.program, GateSpec.programList_toffoli_count_eq_sum]
    rfl
  · rw [AddressPhase.program, GateSpec.programList_cnot_count_eq_sum]
    rfl
  · rw [AddressPhase.program, GateSpec.programList_x_count_eq_sum]
    rfl

private lemma copy_quantumTime (width : Nat) :
    (AddressCopy.program width).evaluatedEventDepth Resource.Event.quantumDuration = 1 :=
  (UnitaryCircuit.unitaryCircuit_quantumDuration_eq_unit_depth
    (AddressCopy.program width) .empty .empty).trans (AddressCopy.program_unitDepth width)

private lemma phase_quantumTime (width : Nat) :
    (AddressPhase.program width).evaluatedEventDepth Resource.Event.quantumDuration = 3 := by
  rw [AddressPhase.program, GateSpec.programList_quantumTime]
  rfl

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.AddressPreparation

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.SelectionScan

noncomputable section

open EncodedBit WindowLookup

private lemma callback_singleQubit_count (width : Nat)
    (label : Fin (2 ^ NumberTheory.SharedEEA.ScanMetadata.addressWidth width)) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (callback width label).eventCost = 0 := by
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost, callback_trace]
  split <;> simp [ResourcePool.ofList_cons, ResourcePool.ofList_nil]

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.SelectionScan

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledSignQuotient

noncomputable section

open EncodedBit

private lemma low_pool (width : Nat) :
    (LowShiftIncrement.program width).eventCost =
      (Addition.HRS.controlledBorrowedIncrementProgram width.size).eventCost := by
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost, LowShiftIncrement.program_eventTrace,
    UnitaryCircuit.ofList_eventTrace_eq_eventCost]
  exact (Addition.HRS.hrsPlacedIncrement_resources _ _ (fun _ => 1)).1

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledSignQuotient
