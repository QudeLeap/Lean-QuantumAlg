/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Seed.Value
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Runtime.Ports
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement.Coordinates.Words
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement.Coordinates.Metadata

/-! # The same four seed wires through the resident, Window, and runtime layouts -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed

noncomputable section

open EncodedBit
open MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentReuse.WidthPlacement ControlledResidentWidthPlacement

/-- Lift the original four source positions into the complete point frame. -/
def pointTarget (capacity : Nat) (positive : 0 < capacity.size) :
    EncodedBit.Word (Frame.encoding capacity) 4 :=
  ⟨fun index => registerBit capacity ((ResidentSeed.target capacity positive).bit index)⟩

/-- Lifting the original source positions preserves their actual wire injectivity. -/
lemma pointTarget_distinct (capacity : Nat) (positive : 0 < capacity.size) :
    Function.Injective (fun index => ((pointTarget capacity positive).bit index).wire) := by
  intro first second same
  apply ResidentSeed.target_distinct capacity positive
  apply Fin.ext
  have positions := congrArg Fin.val same
  exact positions

/-- The three extra word positions are transported independently of the enclosing register. -/
private lemma extendedWord_seed_tail {small capacity : Nat} (within : small ≤ capacity)
    (index : Fin 4) (tail : index.val < 3) :
    extendedWord within ⟨small + 2 - index.val, by omega⟩ =
      ⟨capacity + 2 - index.val, by omega⟩ := by
  apply Fin.ext
  have outside : ¬small + 2 - index.val < small := by omega
  change (if payload : small + 2 - index.val < small then
    (⟨small + 2 - index.val, by omega⟩ : Fin (capacity + 3))
    else ⟨capacity + (small + 2 - index.val - small), by omega⟩).val =
      capacity + 2 - index.val
  rw [dite_eq_right outside]
  change capacity + (small + 2 - index.val - small) = capacity + 2 - index.val
  omega

/-- The numerical low bit is the last big-endian field position at either width. -/
private lemma binaryWord_last {small capacity : Nat} (within : small ≤ capacity)
    (positive : 0 < small) (capacityPositive : 0 < capacity) :
    binaryWord within ⟨small - 1, by omega⟩ = ⟨capacity - 1, by omega⟩ := by
  apply Fin.ext
  rw [binaryWord_value]
  change capacity - small + (small - 1) = capacity - 1
  omega

/-- Tail positions and the coefficient-length low bit select the same carrier wires. -/
lemma carrier_pointTarget {small capacity : Nat} (within : small ≤ capacity)
    (smallPositive : 0 < small.size) (capacityPositive : 0 < capacity.size) (index : Fin 4) :
    carrierBit within ((pointTarget small smallPositive).bit index) =
      (pointTarget capacity capacityPositive).bit index := by
  dsimp only [pointTarget, ResidentSeed.target]
  by_cases tail : index.val < 3
  · simp only [dite_eq_left tail]
    rw [firstWord_lens]
    exact congrArg (fun position : Fin (capacity + 3) =>
      registerBit capacity (firstWordBit capacity position))
      (extendedWord_seed_tail within index tail)
  · simp only [dite_eq_right tail]
    rw [carrier_coefficientLengthBit]
    exact congrArg (fun position : Fin capacity.size =>
      registerBit capacity (coefficientLengthBit capacity position))
      (binaryWord_last (Nat.size_le_size within) smallPositive capacityPositive)

/-- The address and extra-selector suffix retain every label beside the four point targets. -/
def windowTarget (capacity : Nat) (positive : 0 < capacity.size) :
    EncodedBit.Word (Window.encoding capacity) 4 :=
  ⟨fun index => Window.pointBit capacity ((pointTarget capacity positive).bit index)⟩

/-- The retained address suffix adds no collision between the four seed targets. -/
lemma windowTarget_distinct (capacity : Nat) (positive : 0 < capacity.size) :
    Function.Injective (fun index => ((windowTarget capacity positive).bit index).wire) := by
  intro first second same
  apply pointTarget_distinct capacity positive
  apply Fin.ext
  have values := congrArg (fun position : Fin (Window.encoding capacity).width => position.val)
    same
  change ((pointTarget capacity positive).bit first).wire.val =
    ((pointTarget capacity positive).bit second).wire.val at values
  exact values

/-- The original Window remains to the right of the separately owned runtime workspace. -/
def runtimeTarget (w : Nat) : EncodedBit.Word (RuntimeBank.prefixEncoding w) 4 :=
  ⟨fun index => Call.Runtime.windowBit w
    ((windowTarget (w + 1) (Nat.size_pos.mpr (Nat.zero_lt_succ w))).bit index)⟩

/-- The intrinsic source's full bit lens equals the actual runtime target, with no state premise. -/
lemma runtimeTarget_carrier (w small : Nat) (within : small ≤ w + 1)
    (positive : 0 < small.size) (index : Fin 4) :
    Call.Runtime.windowBit w (Window.pointBit (w + 1)
      (carrierBit within ((pointTarget small positive).bit index))) =
        (runtimeTarget w).bit index :=
  congrArg (fun bit => Call.Runtime.windowBit w (Window.pointBit (w + 1) bit))
    (carrier_pointTarget within positive (Nat.size_pos.mpr (Nat.zero_lt_succ w)) index)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed
