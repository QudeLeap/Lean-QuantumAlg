/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Original.Readout
import all QuantumAlg.Core.Execution.Store.Ext

/-! # The scoped sampler writes and reads the exact original typed measurement cells -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace

noncomputable section

private lemma readout_eq_of_wire_key {ctx : RuntimeCtx .quantum} (first second : ZReadout ctx)
    (wire : first.wire = second.wire) (key : first.output.key = second.output.key) :
    first = second := by
  rcases first with ⟨left, first⟩
  rcases second with ⟨right, second⟩
  change left = right at wire
  subst right
  have storage := CStorageRef.storageRef_eq_of_key first.toCStorageRef second.toCStorageRef key
  rcases first with ⟨first, _⟩
  rcases second with ⟨second, _⟩
  cases storage
  rfl

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G] (capacity : Nat)
    {inner : RuntimeCtx .quantum}

local notation "outer" => readoutContext geometry G capacity
local notation "width" => (geometry.phaseWidth + geometry.phaseWidth)

private def liftedSampleCell (transport : Transport outer inner)
    (slot : Fin capacity) (index : Fin width) : CWriteRef inner (.finite 2) :=
  transport.liftWrite (sampleCell geometry G capacity slot index)

private lemma liftedSampleCell_keys_injective (transport : Transport outer inner) :
    Function.Injective (fun index : Fin capacity × Fin width =>
      (liftedSampleCell geometry G capacity transport index.1 index.2).key) := by
  intro first second same
  apply sampleCell_keys_injective geometry G capacity
  simpa only [liftedSampleCell, Transport.liftWrite_key] using same

private lemma liftedExponentPosition
    (same : (outer).quantumLayout.wires = inner.quantumLayout.wires) (index : Fin width) :
    positionsOfEqualWires (outer).quantumLayout inner.quantumLayout same
      (readoutPosition geometry G capacity index) =
    originalExponentPosition geometry ((readoutWires geometry G capacity).trans same) index := by
  apply inner.quantumLayout.position_eq_of_identity_eq
  apply congrArg QuantumWire.identity
  exact (wireAtCorrespondingPosition (outer).quantumLayout inner.quantumLayout same
    (readoutPosition geometry G capacity index)).trans
      ((wireAtCorrespondingPosition geometry.layout (outer).quantumLayout
        (readoutWires geometry G capacity) (Fin.castAdd geometry.orderWidth index)).trans
      (wireAtCorrespondingPosition geometry.layout inner.quantumLayout
        ((readoutWires geometry G capacity).trans same)
        (Fin.castAdd geometry.orderWidth index)).symm)

private lemma liftedSample_measurement (transport : Transport outer inner)
    (same : (outer).quantumLayout.wires = inner.quantumLayout.wires)
    (slot : Fin capacity) (index : Fin width) :
    liftReadout transport same (measureSample geometry G capacity slot index) =
      nativeReadout geometry ((readoutWires geometry G capacity).trans same)
        (liftedSampleCell geometry G capacity transport slot) index := by
  apply readout_eq_of_wire_key
  · exact liftedExponentPosition geometry G capacity same index
  · have measured := liftReadout_key transport same (measureSample geometry G capacity slot index)
    rw [measureSample, QubitReadouts.readout_key] at measured
    have wanted := QubitReadouts.readout_key
      (originalExponentPosition geometry ((readoutWires geometry G capacity).trans same) index)
      (originalExponentQubit geometry ((readoutWires geometry G capacity).trans same) index)
      (liftedSampleCell geometry G capacity transport slot index)
    exact measured.trans ((Transport.liftWrite_key transport
      (sampleCell geometry G capacity slot index)).symm.trans wanted.symm)

/-- The actual scoped readouts transport each original wire and its destination. -/
lemma liftedSample_readouts (transport : Transport outer inner)
    (same : (outer).quantumLayout.wires = inner.quantumLayout.wires) (slot : Fin capacity) :
    List.ofFn (fun index => liftReadout transport same
      (measureSample geometry G capacity slot index)) =
    List.ofFn (nativeReadout geometry ((readoutWires geometry G capacity).trans same)
      (liftedSampleCell geometry G capacity transport slot)) :=
  congrArg List.ofFn
    (funext (liftedSample_measurement geometry G capacity transport same slot))

/-- The actual recovery read vector uses these same cells after lifting. -/
lemma liftedSample_reads (transport : Transport outer inner) (slot : Fin capacity) :
    transport.liftInput (sampleRead geometry G capacity slot) =
      nativeSample geometry (liftedSampleCell geometry G capacity transport slot) := rfl

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
