/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Offset.Totals
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Point.Program.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Point.Distance.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Point.Difference.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Distance.Comparison.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Distance.Prefix.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Offset.Loading.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Signed.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.PoolMax

/-! # Literal fixed native coordinates of the borrowed-modulus lattice scan -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable (oracles : OracleModel)

/-- The three original dot products and all fixed squared-distance operations. -/
def fixedPrefixEvents (width : Nat) : List (Resource.Event (recoveryLiteralModel oracles)) :=
  let column : List (Resource.Event (recoveryLiteralModel oracles)) :=
    [.classicalOperation (.wordBinary .mulLow width),
      .classicalOperation (.wordBinary .mulLow width),
      .classicalOperation (.wordBinary .add width),
      .classicalOperation (.wordBinary .mulLow width),
      .classicalOperation (.wordBinary .add width)]
  [.classicalOperation (.wordBinary .bitXor width),
    .classicalOperation (.wordBinary .bitXor width),
    .classicalOperation (.wordBinary .bitXor width),
    .classicalOperation (.wordBinary .add width),
    .classicalOperation (.wordBinary .add width),
    .classicalOperation (.wordBinary .add width)] ++
    (column ++ column ++ column) ++
    [.classicalOperation (.wordBinary .sub width),
      .classicalOperation (.wordBinary .sub width),
      .classicalOperation (.wordBinary .sub width)] ++ column

/-- Every fixed distance-prefix coordinate is present at the zero base offset. -/
lemma actualPrefix_eq_literal (width : Nat) :
    LatticeCandidateDistancePrefix.prefixTrace
      (model := recoveryLiteralModel oracles) width (0, 0, 0) =
      fixedPrefixEvents oracles width := rfl

/-- The original two scaled comparisons and their exact native operations. -/
def literalScaleEvents (width : Nat) : List (Resource.Event (recoveryLiteralModel oracles)) :=
  let copyScale : List (Resource.Event (recoveryLiteralModel oracles)) :=
    [.classicalOperation (.wordUnary .copy width),
      .classicalOperation (.wordUnary .shiftLeft width),
      .classicalOperation (.wordUnary .shiftLeft width),
      .classicalOperation (.wordUnary .shiftLeft width)]
  copyScale ++ [.classicalOperation (.wordBinary .mulLow width)] ++ copyScale ++
    [.classicalOperation (.wordBinary .add width),
      .classicalOperation (.wordBinary .lessThan width)]

/-- The fixed scaling prefix has the same 11 exact native event labels. -/
lemma actualScale_eq_literal (width : Nat) :
    LatticeNearTargetScale.scaleTrace (model := recoveryLiteralModel oracles) width =
      literalScaleEvents oracles width := rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
