/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WirePlacement.Subsystem.Size
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Reuse
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Reuse.Forward

/-! # Native construction size of the placed normal and reused inversion -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion

noncomputable section

open EncodedBit MAU.Inversion.SharedEEA.Scanned

private lemma resident_size (modulus : Nat) (nontrivial : 1 < modulus) :
    (ControlledResident.program modulus nontrivial).size =
      2 + (ControlledParallel.program modulus nontrivial).size := by
  let groupedWidth := (ControlledResidentFrame.groupedEncoding modulus.size).width
  let inner : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical groupedWidth).toQuantum :=
    UnitaryCircuit.onBinaryPrefix (ControlledResidentFrame.savedEncoding modulus.size).width
      (ControlledParallel.program modulus nontrivial)
  have innerSize : inner.size = 1 + (ControlledParallel.program modulus nontrivial).size :=
    UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size
      (ControlledResidentFrame.savedEncoding modulus.size).width
      (ControlledParallel.program modulus nontrivial)
  calc
    _ = 1 + inner.size := FullPlacement.place_size
      (ControlledResidentFrame.layout modulus.size) inner
    _ = 1 + (1 + (ControlledParallel.program modulus nontrivial).size) :=
      congrArg (fun size : Nat => 1 + size) innerSize
    _ = _ := by omega

private lemma resident_normal_size (modulus : Nat) (nontrivial : 1 < modulus) :
    (ControlledResidentNormal.program modulus nontrivial).size =
      3 + (ControlledParallel.program modulus nontrivial).size := by
  rw [ControlledResidentNormal.program, FullPlacement.place_size, resident_size]
  omega

private lemma resident_forward_size (modulus : Nat) (nontrivial : 1 < modulus) :
    (ControlledResidentReuse.forward modulus nontrivial).size =
      4 + (ControlledParallel.program modulus nontrivial).size := by
  rw [ControlledResidentReuse.forward, FullPlacement.place_size, resident_normal_size]
  omega

private lemma width_place_size {small capacity : Nat} (within : small ≤ capacity)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (ControlledResidentFrame.encoding small).width).toQuantum) :
    (ControlledResidentWidthPlacement.place within body).size = 2 + body.size :=
  WireSubsystem.program_size (ControlledResidentWidthPlacement.subsystem within)
    (ControlledResidentWidthPlacement.encoding_total small)
    (ControlledResidentWidthPlacement.encoding_total capacity) body

/-- The point-frame normal circuit adds five actual placement nodes. -/
lemma normal_size (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) :
    (Normal.program modulus capacity within nontrivial).size =
      5 + (ControlledParallel.program modulus nontrivial).size := by
  have placed := width_place_size within (ControlledResidentNormal.program modulus nontrivial)
  rw [resident_normal_size] at placed
  change (ControlledResidentWidthPlacement.place within
    (ControlledResidentNormal.program modulus nontrivial)).size = _
  omega

/-- The point-frame reused forward retains the original extra work-role placement. -/
lemma forward_size (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) :
    (Reuse.forward modulus capacity within nontrivial).size =
      6 + (ControlledParallel.program modulus nontrivial).size := by
  have placed := width_place_size within (ControlledResidentReuse.forward modulus nontrivial)
  rw [resident_forward_size] at placed
  change (ControlledResidentWidthPlacement.place within
    (ControlledResidentReuse.forward modulus nontrivial)).size = _
  omega

/-- The actual intrinsic backward pays reversal overhead before its placement. -/
lemma backward_size_le (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) :
    (Reuse.backward modulus capacity within nontrivial).size ≤
      9 + 2 * (ControlledParallel.program modulus nontrivial).size := by
  calc
    _ = 2 + (ControlledResidentReuse.backward modulus nontrivial).size :=
      width_place_size within (ControlledResidentReuse.backward modulus nontrivial)
    _ ≤ _ := by
      have reversed := AlgorithmGate.oracleFreeAdjoints_size_le .empty
        (ControlledResidentReuse.forward modulus nontrivial)
      change (ControlledResidentReuse.backward modulus nontrivial).size + 1 ≤
        2 * (ControlledResidentReuse.forward modulus nontrivial).size at reversed
      rw [resident_forward_size] at reversed
      omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion
