/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Native
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Reuse
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Suffix
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.ClockDecode.Gates
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.SourceWord

/-!
# The original m-only paired native EEA core in the complete runtime point bank

This is the actual original cycle with four real paired bodies and its real
boundary, repeated 2m-1 times, followed by the complete original retained-clock
decoder. Normal and Reuse retain their different original physical layouts.
Modulus-dependent load, fold, correction and unload remain separate paid stages.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Runtime

noncomputable section

open QuantumAlg EncodedBit MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

/-- Complete original orientation and normal placement of an already controlled fixed core. -/
def normalCoreAt (width : Nat)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (ControlledFrame.encoding width).width).toQuantum) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Frame.encoding width).width).toQuantum :=
  (ControlledResidentNormal.layout width).place
    ((ControlledResidentFrame.layout width).place
      (UnitaryCircuit.onBinaryPrefix (ControlledResidentFrame.savedEncoding width).width body))

/-- The original fixed paired cycles are followed by the complete actual clock decoder. -/
def pairedCore (width : Nat) (enough : 2 ≤ width.size) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (ControlledFrame.encoding width).width).toQuantum :=
  (UnitaryCircuit.iterate (2 * width - 1) (ControlledParallel.cycleProgram width enough)).seq
    (ControlledSourceWord.program width (ClockDecode.gates width))

lemma pairedCore_eventTrace (width : Nat) (enough : 2 ≤ width.size) :
    (pairedCore width enough).eventTrace =
      (UnitaryCircuit.iterate (2 * width - 1)
        (ControlledParallel.cycleProgram width enough)).eventTrace ++
      (ControlledSourceWord.program width (ClockDecode.gates width)).eventTrace :=
  UnitaryCircuit.seq_eventTrace _ _

/-- Original orientation and Normal placement follow both complete native core stages. -/
def normalCore (width : Nat) (enough : 2 ≤ width.size) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Frame.encoding width).width).toQuantum :=
  normalCoreAt width (pairedCore width enough)

/-- Multiplication retains the original A/Y-reused placement around the same native core. -/
def reuseCore (width : Nat) (enough : 2 ≤ width.size) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Frame.encoding width).width).toQuantum :=
  (ControlledResidentReuse.layout width).place (normalCore width enough)

/-- Complete intrinsic construction precedes its real capacity injection and paid prefix offset. -/
def bankCore {w width : Nat} (within : width ≤ w + 1)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Frame.encoding width).width).toQuantum) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum :=
  UnitaryCircuit.onBinarySuffix (RuntimeWorkspace.encoding w).width
    (UnitaryCircuit.onBinaryPrefix (RuntimeBank.suffixEncoding w).width (place within body))

lemma normalCoreAt_eventTrace (width : Nat)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (ControlledFrame.encoding width).width).toQuantum) :
    (normalCoreAt width body).eventTrace = body.eventTrace := by
  unfold normalCoreAt
  erw [FullPlacement.place_eventTrace, FullPlacement.place_eventTrace,
    UnitaryCircuit.unitaryCircuit_onBinaryPrefix_eventTrace]

lemma normalCore_eventTrace (width : Nat) (enough : 2 ≤ width.size) :
    (normalCore width enough).eventTrace = (pairedCore width enough).eventTrace :=
  normalCoreAt_eventTrace width _

lemma reuseCore_eventTrace (width : Nat) (enough : 2 ≤ width.size) :
    (reuseCore width enough).eventTrace = (normalCore width enough).eventTrace :=
  (ControlledResidentReuse.layout width).place_eventTrace _

lemma bankCore_eventTrace {w width : Nat} (within : width ≤ w + 1)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Frame.encoding width).width).toQuantum) :
    (bankCore within body).eventTrace = body.eventTrace := by
  unfold bankCore
  erw [UnitaryCircuit.unitaryCircuit_onBinarySuffix_eventTrace,
    UnitaryCircuit.unitaryCircuit_onBinaryPrefix_eventTrace, place_eventTrace]
  rfl

private lemma metadata_enough (width : Nat) (supported : 2 ≤ width) : 2 ≤ width.size := by
  have monotone := Nat.size_le_size supported
  exact monotone

/-- Every stored arm is total; invalid zero/one arms execute the actual identity. -/
def normalBody {w width : Nat} (within : width ≤ w + 1) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum :=
  if supported : 2 ≤ width then bankCore within (normalCore width (metadata_enough width supported))
  else UnitaryCircuit.identity AlgorithmGate.model .empty _

/-- Multiplication retains the original Reuse core, with the same total invalid arms. -/
def reuseBody {w width : Nat} (within : width ≤ w + 1) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum :=
  if supported : 2 ≤ width then bankCore within (reuseCore width (metadata_enough width supported))
  else UnitaryCircuit.identity AlgorithmGate.model .empty _

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Runtime
