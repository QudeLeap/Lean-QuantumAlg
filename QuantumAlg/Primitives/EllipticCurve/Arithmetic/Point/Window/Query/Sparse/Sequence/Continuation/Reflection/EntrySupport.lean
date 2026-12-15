/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.Label
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Normal.Label
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded

/-! # The actual reflection-entry column uses a clean existing word -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section

open Execution

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx)
  (data : Finish.WordInputs params capacity)

private abbrev reflectionEntry : Raw capacity :=
  Chain.Normal.step capacity
    (Enable.step capacity physical.stream physical.width physical.widthBound
      (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
        data.input data.numerator data.flags data.address))

/-- The fixed seed, enable and inverse normal test leave the same Work1 zero. -/
private lemma reflection_entry_work1_zero :
    Frame.work1 (reflectionEntry physical data).1 = 0 := by
  let flags : Frame.Controls :=
    (data.flags.1, (reflectionOutputNormal physical data, data.flags.2.2))
  have toggled := Normal.step_enabled_seed (Arithmetic.Sparse.modulus params) capacity
    data.seedWithin data.input data.numerator data.flags data.address physical.stream
    physical.width physical.widthBound
  have read := congrArg (fun state : Raw capacity => Frame.work1 state.1) toggled
  have retained := Enable.step_full_payload_word capacity
    (Call.Phase.Enable.capacity_pos params physical.within) physical.stream physical.width
    physical.widthBound .work1 (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      data.seedWithin data.input data.numerator flags data.address)
  exact read.trans (retained.trans (Inversion.Normal.Readout.seeded_work1_zero
    (Arithmetic.Sparse.modulus params) capacity data.seedWithin data.input data.numerator flags))

/-- The actual previously returned target word stays canonical through the same toggles. -/
private lemma reflection_entry_work2_canonical :
    (Frame.work2 (reflectionEntry physical data).1).val < Arithmetic.Sparse.modulus params :=
  (congrArg Fin.val (reflection_toggled_input physical data)).trans_lt data.inputBound

end

end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
