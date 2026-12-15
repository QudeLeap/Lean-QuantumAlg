/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Coordinates

/-! # The actual selected digit appends to its original input exponent prefix -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def actual_selected_digit_extends_input {ctx : RuntimeCtx .quantum}
    {total active before later : Nat} (ports : Ports ctx total active)
    (within : before + (active + later) = total + total)
    (start : before = if ports.stream.val = 0 then ports.start else total + ports.start)
    (original : ((Qubits total).prod (Qubits total)).Index) (digit : Bits active) :=
  let source := (binaryEquiv total).symm (selectedStreamLabel ports original)
  let word := pairedLabelEquiv total _ within original
  let selected := (segmentPartition before active later word).1
  let advance := selected_segment_input_prefix ports within start original
  let startBound := (Nat.le_add_right ports.start active).trans ports.within
  let saved := Partner.prefixBits ports.start startBound source
  let retain := Partner.blockBits ports.start active saved
  fun (seen : binaryEquiv active digit = selected) =>
    let exactDigit := (binaryEquiv active).injective
      (((binaryEquiv active).apply_symm_apply selected).trans seen.symm)
    PLift.up (advance.trans (congrArg retain exactDigit))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
