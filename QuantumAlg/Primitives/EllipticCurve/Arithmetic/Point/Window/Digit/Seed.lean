/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Flags.Retained
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber

/-!
# The original digit word preserves the complete seeded Window data

Only the selected C or W flag and the selected address bits may change.
The full EEA data, both original operands, normal flag and entire suffix
are retained. The modulus, capacity and input flags are arbitrary; this
mathematical lens uses no G5, query execution, support or inverse hypothesis.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open QuantumAlg EncodedBit BinaryLabelEncoding EncodedBit.WindowLookup
noncomputable section

private lemma digit_flip_seed (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (suffix : Extra capacity) (index : Fin (width + 1)) :
    ∃ nextFlags : Frame.Controls, ∃ nextAddress : Address,
      (((Enable.layout capacity stream width bounded).source).bit index).flip
          (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags,
            (address, suffix)) =
        (Inversion.Normal.Readout.seeded modulus capacity within input numerator nextFlags,
          (nextAddress, suffix)) ∧ nextFlags.2.1 = flags.2.1 := by
  refine Fin.cases ?_ (fun index => ?_) index
  · fin_cases stream
    · refine ⟨(!flags.1, flags.2), address, ?_, rfl⟩
      exact congrArg (fun point : Frame.Raw capacity => (point, (address, suffix)))
        (Inversion.Normal.Readout.seeded_retainedFlag_flip modulus capacity within input numerator
          flags (prodLeftBit .bool (.prod .bool .bool) boolBit))
    · refine ⟨(flags.1, (flags.2.1, !flags.2.2)), address, ?_, rfl⟩
      exact congrArg (fun point : Frame.Raw capacity => (point, (address, suffix)))
        (Inversion.Normal.Readout.seeded_retainedFlag_flip modulus capacity within input numerator
          flags (prodRightBit .bool (.prod .bool .bool) (prodRightBit .bool .bool boolBit)))
  · exact ⟨flags, (finIdentityBit 15 ⟨index.val, lt_of_lt_of_le index.isLt bounded⟩).flip address,
      rfl, rfl⟩

private lemma digit_flips_seed (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (input numerator : Fin (2 ^ capacity)) (indices : List (Fin (width + 1)))
    (flags : Frame.Controls) (address : Address) (suffix : Extra capacity) :
    ∃ nextFlags : Frame.Controls, ∃ nextAddress : Address,
      Word.xorConstantIndicesStep (Enable.layout capacity stream width bounded).source indices
          (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags,
            (address, suffix)) =
        (Inversion.Normal.Readout.seeded modulus capacity within input numerator nextFlags,
          (nextAddress, suffix)) ∧ nextFlags.2.1 = flags.2.1 := by
  induction indices generalizing flags address with
  | nil => exact ⟨flags, address, rfl, rfl⟩
  | cons index rest ih =>
      obtain ⟨nextFlags, nextAddress, actual, normal⟩ :=
        digit_flip_seed modulus capacity within stream width bounded input numerator
          flags address suffix index
      obtain ⟨lastFlags, lastAddress, remaining, sameNormal⟩ := ih nextFlags nextAddress
      exact ⟨lastFlags, lastAddress,
        (congrArg (Word.xorConstantIndicesStep
          (Enable.layout capacity stream width bounded).source rest) actual).trans remaining,
        sameNormal.trans normal⟩

/-- The original digit setter changes only the real selected flags/address, retaining all else. -/
lemma digit_set_seed (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (suffix : Extra capacity) (digit : Fin (2 ^ (width + 1))) :
    ∃ nextFlags : Frame.Controls, ∃ nextAddress : Address,
      resultSetConstant (Enable.layout capacity stream width bounded).source digit
          (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags,
            (address, suffix)) =
        (Inversion.Normal.Readout.seeded modulus capacity within input numerator nextFlags,
          (nextAddress, suffix)) ∧ nextFlags.2.1 = flags.2.1 := by
  unfold resultSetConstant
  rw [Word.xorConstantStep_eq_indicesStep]
  exact digit_flips_seed modulus capacity within stream width bounded input numerator _
    flags address suffix

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
