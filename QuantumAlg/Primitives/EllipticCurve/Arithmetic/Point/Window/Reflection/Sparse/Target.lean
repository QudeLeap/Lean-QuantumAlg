/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Reflection.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Reflection.Setter
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.WordUpdate

/-! # Complete original Window label and full X value of the actual reflection child -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Reflection.Sparse
noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)

/-- Only X changes; Y, A, flags, metadata and both original suffix words are retained. -/
lemma step_full_setter (state : Raw capacity) :
    step params within state =
      resultSetConstant (resultWord (Nat.le_refl capacity) .work2)
        (Frame.work2 (step params within state).1) state :=
  (congrArg (fun point : Frame.Raw capacity => (point, state.2))
    (Native.SparseReflection.Physical.full_setter within WordPort.work2
      (Call.Phase.Enable.capacity_pos params within) (pivot params) state.1)).trans
        (Inversion.Normal.Readout.window_setWord .work2 _ state.1 state.2).symm

/-- The same actual physical X output is E-controlled p-minus-one-minus-X, at full capacity. -/
lemma step_target_value (state : Raw capacity)
    (canonical : (Frame.work2 state.1).val < Arithmetic.Sparse.modulus params) :
    (Frame.work2 (step params within state).1).val =
      if (Enable.outputBit capacity).get state then
        Arithmetic.Sparse.modulus params - 1 - (Frame.work2 state.1).val
      else (Frame.work2 state.1).val := by
  have actual := Native.SparseReflection.Physical.full_target_value within WordPort.work2
    (Call.Phase.Enable.capacity_pos params within) (pivot params) state.1 canonical
  have control :
      (Call.Phase.Enable.flag capacity (Call.Phase.Enable.capacity_pos params within)).get state.1 =
        (Enable.outputBit capacity).get state :=
    congrArg (fun bit : EncodedBit (encoding capacity) => bit.get state)
      (Call.Phase.Enable.window_flag capacity (Call.Phase.Enable.capacity_pos params within))
  exact actual.trans (congrArg (fun selected : Bool => if selected then
    Arithmetic.Sparse.modulus params - 1 - (Frame.work2 state.1).val
      else (Frame.work2 state.1).val) control)

end
end Reflection.Sparse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
