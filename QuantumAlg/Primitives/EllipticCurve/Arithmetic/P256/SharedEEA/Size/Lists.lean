/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Size.Serial
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.SharedEEA.Initialization
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.SharedEEA.Completion
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Counts.Shift
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Counts.Predicates.Program

/-! # Static sizes of the actual literal P-256 EEA words -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel

noncomputable section

open EncodedBit

private lemma size_eq_of_time_eq {size time count : Nat}
    (shape : size = 2 * time + 1) (exactTime : time = count) :
    size = 2 * count + 1 :=
  shape.trans (congrArg (fun amount : Nat => 2 * amount + 1) exactTime)

private abbrev p256 := EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.modulus

lemma p256_load_size : (ControlledInitialization.loadProgram p256).size = 255 :=
  size_eq_of_time_eq (load_size_time p256) ControlledInitialization.p256_loadProgram_quantumTime

lemma p256_initialization_size : (ControlledInitialization.program p256).size = 10482199 :=
  size_eq_of_time_eq (initialization_size_time p256)
    ControlledInitialization.p256_program_quantumTime

lemma p256_completion_size : (ControlledCompletion.program p256).size = 14192303 :=
  size_eq_of_time_eq (completion_size_time p256)
    ControlledCompletion.p256_program_quantumTime

lemma p256_unload_size : (ControlledCompletion.unloadProgram p256).size = 1035 :=
  size_eq_of_time_eq (unload_size_time p256)
    ControlledCompletion.p256_unloadProgram_quantumTime

lemma p256_shift_size (selected : Bool) :
    (ControlledShiftBlock.program 256 selected).size = if selected then 6345 else 6357 := by
  cases selected
  · exact size_eq_of_time_eq (shift_size_time 256 false)
      (ControlledShiftBlock.p256_program_quantumTime false)
  · exact size_eq_of_time_eq (shift_size_time 256 true)
      (ControlledShiftBlock.p256_program_quantumTime true)

lemma p256_phase_update_size (zero : Bool) :
    (ControlledPhaseUpdates.program 256 (by decide) zero).size =
      if zero then 1293 else 609 := by
  cases zero
  · exact size_eq_of_time_eq (phase_size_time 256 (by decide) false)
      (ControlledPhaseUpdates.p256_program_quantumTime false)
  · exact size_eq_of_time_eq (phase_size_time 256 (by decide) true)
      (ControlledPhaseUpdates.p256_program_quantumTime true)

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel
