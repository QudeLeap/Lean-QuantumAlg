/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Native
import all QuantumAlg.Components.Encoded.BitGates.WirePlacement.Subsystem.Gates.Support

/-!
# Actual coherent outer control of runtime multiplication on the complete point bank

Both control and arbitrary dirty work name real original point-frame systems.
Physical separation is proved against the entire actual native support. Each
source instruction pays the existing dirty-work lowering. The inactive branch
is identity for every complete label, without canonical or zero-bank promises.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeControlled

noncomputable section

open QuantumAlg EncodedBit GateSpec BinaryLabelEncoding
open QuantumAlg.MAU.Multiplication.RuntimeModulus
open RuntimeCoordinates

/-- Lift an existing point bit into the same real paid-prefix ambient frame. -/
def frameBit (w capacity : Nat) (bit : EncodedBit (Frame.encoding capacity)) :
    EncodedBit (RuntimeWorkspace.prefixEncoding w capacity) :=
  prodRightBit (RuntimeWorkspace.encoding w) (Frame.encoding capacity) bit

/-- This predicate excludes actual selected payload wires, with no value/cleanliness claim. -/
def PayloadSeparate {w capacity : Nat} (within : w ≤ capacity) (ports : Ports)
    (bit : EncodedBit (Frame.encoding capacity)) : Prop :=
  ∀ role index, ((ports role).fieldBit within index).wire ≠ bit.wire

lemma frameBit_outside {w capacity : Nat} (within : w ≤ capacity) (ports : Ports)
    (bit : EncodedBit (Frame.encoding capacity)) (separate : PayloadSeparate within ports bit) :
    (frameBit w capacity bit).wire ∉ Set.range (bankSubsystem within ports).wires := by
  rintro ⟨index, same⟩
  change physicalPicks within ports
    ((bankPicks w).symm ((finCongr (bankEncoding_width w)) index)) = _ at same
  cases selected : (bankPicks w).symm ((finCongr (bankEncoding_width w)) index) with
  | inl workspace =>
      rw [selected] at same
      have values := congrArg Fin.val same
      have bounded := ((finCongr (RuntimeWorkspace.encoding_width w).symm) workspace).isLt
      change ((finCongr (RuntimeWorkspace.encoding_width w).symm) workspace).val =
        (RuntimeWorkspace.encoding w).width + bit.wire.val at values
      omega
  | inr payload =>
      rw [selected] at same
      have values := congrArg Fin.val same
      change (RuntimeWorkspace.encoding w).width +
        ((ports payload.1).fieldBit within payload.2.rev).wire.val =
          (RuntimeWorkspace.encoding w).width + bit.wire.val at values
      exact separate payload.1 payload.2.rev (Fin.ext (Nat.add_left_cancel values))

/-- Physical caller-supplied control/work ports, distinct from every runtime source operand. -/
structure Ports {w capacity : Nat} (within : w ≤ capacity) (words : RuntimeCoordinates.Ports) where
  control : EncodedBit (Frame.encoding capacity)
  work : EncodedBit (Frame.encoding capacity)
  control_separate : PayloadSeparate within words control
  work_separate : PayloadSeparate within words work
  different : control.wire ≠ work.wire

private lemma payload_before_suffix {w capacity : Nat} (within : w ≤ capacity)
    (word : WordPort) (index : Fin w) :
    (word.fieldBit within index).wire.val <
      (MAU.Inversion.SharedEEA.Scanned.encoding capacity).width + capacity := by
  rw [WordPort.fieldBit_wire]
  have bounded := (Frame.Field.index within index).isLt
  have scanWidth := MAU.Inversion.SharedEEA.Scanned.encoding_width capacity
  cases word <;> simp only [WordPort.physicalIndex] <;> omega

/-- All original C/N/W suffix controls are separate from the three real payloads. -/
lemma suffix_separate {w capacity : Nat} (within : w ≤ capacity)
    (words : RuntimeCoordinates.Ports) (bit : EncodedBit (Frame.encoding capacity))
    (afterSuffix : (MAU.Inversion.SharedEEA.Scanned.encoding capacity).width + capacity ≤
      bit.wire.val) : PayloadSeparate within words bit := by
  intro role index same
  have before := payload_before_suffix within (words role) index
  have values := congrArg Fin.val same
  omega

/-- Real original C and arbitrary original W form an immediately usable physical control pair. -/
def pointWorkPorts {w capacity : Nat} (within : w ≤ capacity)
    (words : RuntimeCoordinates.Ports) : Ports within words where
  control := Frame.pointControlBit capacity
  work := Frame.workBit capacity
  control_separate := suffix_separate within words (Frame.pointControlBit capacity)
    (by rw [Frame.pointControlBit_wire])
  work_separate := suffix_separate within words (Frame.workBit capacity)
    (by rw [Frame.workBit_wire]; omega)
  different := by
    intro same
    have values := congrArg Fin.val same
    rw [Frame.pointControlBit_wire, Frame.workBit_wire] at values
    omega

private lemma lifted_different {w capacity : Nat} (within : w ≤ capacity)
    (words : RuntimeCoordinates.Ports) (ports : Ports within words) :
    (frameBit w capacity ports.control).wire ≠ (frameBit w capacity ports.work).wire := by
  intro same
  apply ports.different
  apply Fin.ext
  have values := congrArg Fin.val same
  change (RuntimeWorkspace.encoding w).width + ports.control.wire.val =
    (RuntimeWorkspace.encoding w).width + ports.work.wire.val at values
  omega

private lemma gate_separate {w capacity : Nat} (within : w ≤ capacity)
    (words : RuntimeCoordinates.Ports) (bit : EncodedBit (Frame.encoding capacity))
    (separate : PayloadSeparate within words bit)
    (gate : GateSpec (RuntimeWorkspace.prefixEncoding w capacity))
    (present : gate ∈ RuntimeNative.gates within words) :
    GateSpec.bitDisjoint (frameBit w capacity bit) gate := by
  change gate ∈ (Bank.gates (w + 1) w).map
    ((bankSubsystem within words).placeGate
      (RuntimeNative.source_total w) (RuntimeNative.target_total w capacity)) at present
  obtain ⟨original, _present, rfl⟩ := List.mem_map.mp present
  exact (bankSubsystem within words).placeGate_bitDisjoint
    (RuntimeNative.source_total w) (RuntimeNative.target_total w capacity) original
    (frameBit w capacity bit) (fun index same =>
      frameBit_outside within words bit separate ⟨index, same⟩)

/-- Every original source instruction receives the actual coherent dirty-work control lowering. -/
def gates {w capacity : Nat} (within : w ≤ capacity) (words : RuntimeCoordinates.Ports)
    (ports : Ports within words) : List (GateSpec (RuntimeWorkspace.prefixEncoding w capacity)) :=
  GateSpec.listWithDirtyControl (frameBit w capacity ports.control)
    (frameBit w capacity ports.work) (RuntimeNative.gates within words)
    (gate_separate within words ports.control ports.control_separate)
    (gate_separate within words ports.work ports.work_separate)
    (lifted_different within words ports)

lemma gates_step {w capacity : Nat} (within : w ≤ capacity) (words : RuntimeCoordinates.Ports)
    (ports : Ports within words) (state : RuntimeWorkspace.Data w × Frame.Raw capacity) :
    stepList (gates within words ports) state =
      if ports.control.get state.2 then stepList (RuntimeNative.gates within words) state
      else state :=
  GateSpec.listWithDirtyControl_step _ _ _ _ _ _ state

/-- The complete inactive branch preserves arbitrary source, target, work, history and padding. -/
lemma inactive {w capacity : Nat} (within : w ≤ capacity) (words : RuntimeCoordinates.Ports)
    (ports : Ports within words) (state : RuntimeWorkspace.Data w × Frame.Raw capacity)
    (selected : ports.control.get state.2 = false) :
    stepList (gates within words ports) state = state := by
  rw [gates_step, selected]
  rfl

/-- Actual borrowed lowering work is restored on all complete labels. -/
lemma work_restored {w capacity : Nat} (within : w ≤ capacity) (words : RuntimeCoordinates.Ports)
    (ports : Ports within words) (state : RuntimeWorkspace.Data w × Frame.Raw capacity) :
    ports.work.get (stepList (gates within words ports) state).2 = ports.work.get state.2 :=
  GateSpec.listWithDirtyControl_work (frameBit w capacity ports.control)
    (frameBit w capacity ports.work) (RuntimeNative.gates within words)
    (gate_separate within words ports.control ports.control_separate)
    (gate_separate within words ports.work ports.work_separate)
    (lifted_different within words ports) state

/-- The same physical quantum control remains available for later point operations. -/
lemma control_preserved {w capacity : Nat} (within : w ≤ capacity)
    (words : RuntimeCoordinates.Ports) (ports : Ports within words)
    (state : RuntimeWorkspace.Data w × Frame.Raw capacity) :
    ports.control.get (stepList (gates within words ports) state).2 = ports.control.get state.2 :=
  GateSpec.listWithDirtyControl_control (frameBit w capacity ports.control)
    (frameBit w capacity ports.work) (RuntimeNative.gates within words)
    (gate_separate within words ports.control ports.control_separate)
    (gate_separate within words ports.work ports.work_separate)
    (lifted_different within words ports) state

lemma realizes {w capacity : Nat} (within : w ≤ capacity) (words : RuntimeCoordinates.Ports)
    (ports : Ports within words) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (RuntimeWorkspace.prefixEncoding w capacity)
      (programList (QubitLayout.canonical _) .empty (gates within words ports)) environment
      (fun state => if ports.control.get state.2 then
        stepList (RuntimeNative.gates within words) state else state) :=
  realizesList_congrStep (QubitLayout.canonical _) .empty _ (gates_step within words ports)
    environment

/-- All native control costs are counted from the actual lower gate list. -/
lemma toffoli_sum {w capacity : Nat} (within : w ≤ capacity) (words : RuntimeCoordinates.Ports)
    (ports : Ports within words) :
    ((gates within words ports).map GateSpec.toffoliMultiplicity).sum =
      ((RuntimeNative.gates within words).map GateSpec.cnotMultiplicity).sum +
        4 * ((RuntimeNative.gates within words).map GateSpec.toffoliMultiplicity).sum :=
  GateSpec.listWithDirtyControl_toffoliMultiplicity_sum _ _ _ _ _ _

lemma cnot_sum {w capacity : Nat} (within : w ≤ capacity) (words : RuntimeCoordinates.Ports)
    (ports : Ports within words) :
    ((gates within words ports).map GateSpec.cnotMultiplicity).sum =
      ((RuntimeNative.gates within words).map GateSpec.xMultiplicity).sum :=
  GateSpec.listWithDirtyControl_cnotMultiplicity_sum _ _ _ _ _ _

lemma singleQubit_sum {w capacity : Nat} (within : w ≤ capacity)
    (words : RuntimeCoordinates.Ports) (ports : Ports within words) :
    ((gates within words ports).map GateSpec.xMultiplicity).sum = 0 :=
  GateSpec.listWithDirtyControl_xMultiplicity_sum _ _ _ _ _ _

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeControlled
