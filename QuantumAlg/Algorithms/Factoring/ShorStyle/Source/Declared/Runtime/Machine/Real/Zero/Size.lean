/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Zero
import all QuantumAlg.Core.Execution.Circuit.Size

/-! # Static size of the actual zero-attempt public-capacity Shor program -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityZero

noncomputable section

/-- Five retained heads, real initialization and preparation, the empty tail and its paid pack. -/
lemma run_codeSize (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    (width : Nat) (positive : 0 < width) : (run base noQuantum width positive).code.size = 17 := by
  let n := geometryIndex width
  let shapeAt := fun k => AlgorithmRun (CapacityQuery.model k) base
    (post base noQuantum width) (.option (.unsignedWord k))
  let original : shapeAt (modulusBits n) :=
    atGeometry base noQuantum n
  have transfer (k : Nat) (same : modulusBits n = k) :
      (cast (congrArg shapeAt same) original).code.size = 17 := by
    subst k
    change (atGeometry base noQuantum n).code.size = 17
    rfl
  exact transfer width (geometry_width width)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityZero
