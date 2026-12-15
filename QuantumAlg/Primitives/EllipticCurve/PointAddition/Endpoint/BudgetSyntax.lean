/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.PointAddition.ClosedForms

/-! # Literal native depth of the controlled point-addition circuit -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ControlledPointAddition

/-- Expand the source schedule's independent width-only depth allowance. -/
macro "controlledPointAddDepth% " argument:term:max : term =>
  `(let width : Nat := $argument
    let tail := width - 1
    let arithmeticWidth := tail.succ
    let counter := Nat.clog 2 (2 * width)
    let square := arithmeticWidth ^ 2
    let terminating := 8 * arithmeticWidth + 24 * counter + 5
    let active := 2 * terminating + 370 * tail + 274
    let foldLength := 2 * arithmeticWidth * (24 * counter + 11 + 3 * active)
    let correctionLength := 108 * square + 105 * arithmeticWidth
    let corrections := 99 * arithmeticWidth + 92 + counter * (3 * correctionLength) +
      correctionLength
    let inversionLength := 2 * foldLength + 2 * corrections + 2 * correctionLength +
      (56 * arithmeticWidth + 45)
    let correctionCnot := 48 * square + 43 * arithmeticWidth
    let inversionCnot := 2 * (2 * arithmeticWidth * (4 * tail + 13)) +
      2 * (39 * arithmeticWidth + 30 + counter * (2 * arithmeticWidth) + correctionCnot) +
      2 * correctionCnot + (26 * arithmeticWidth + 14)
    let correctionToffoli := 60 * square
    let inversionToffoli :=
      2 * (2 * arithmeticWidth * (1114 * tail + 8 * counter + 72 * (counter - 1) + 801)) +
      2 * (60 * arithmeticWidth + counter * (228 * square + 43 * arithmeticWidth) +
        correctionToffoli) + 2 * correctionToffoli + 30 * arithmeticWidth
    let variableEvents := 230 * width ^ 2 + 119 * width
    let variableCnot := 62 * width ^ 2 + 43 * width
    let variableToffoli := 168 * width ^ 2 + 14 * width
    let additionLength := 76 * width + 20 + 10 * (116 * width + 15) + 6 * variableEvents +
      2 * (2 * inversionLength + 2 * width + variableEvents)
    let additionCnot := 76 * width + 10 * (8 * width + 1) + 6 * variableCnot +
      2 * (2 * inversionCnot + 2 * width + variableCnot)
    let additionToffoli := 10 * (108 * width + 14) + 6 * variableToffoli +
      2 * (2 * inversionToffoli + variableToffoli)
    34 * width + 16 + 2 * additionLength + 2 * additionCnot + 10 * additionToffoli)

lemma literal_controlledPointAddDepth (width : Nat) :
    controlledPointAddDepth% width = circuitDepthBound width := rfl

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ControlledPointAddition
