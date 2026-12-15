/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Parameters
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Initialization
import all QuantumAlg.Components.Gates.ClassicalMask.Bank.Word

/-! # Runtime query target words live in the original measured Window bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

open Execution EncodedBit EncodedBit.WindowLookup Gate.ClassicalMask

noncomputable section

variable {ctx : RuntimeCtx .quantum} {w : Nat} (stream : Fin 2) (port : WordPort)
  (high low : Nat) (bounded : high + low ≤ 15) (fits : 2 ^ low ≤ w)
  (bank : OwnedBank ctx)
  (wires : (RuntimeBank.Initialization.windowLayout w).toQuantum.wires = bank.layout.wires)

private def runtimeQueryResultTarget : OwnedTarget ctx w :=
  let frame := Window.unlookup (Nat.le_succ w) stream port high low bounded fits
  bank.wordTarget (RuntimeBank.Initialization.windowLayout w) wires
    frame.result frame.resultDistinct

private def runtimeQueryLowTarget : OwnedTarget ctx (2 ^ low) :=
  let frame := Window.unlookup (Nat.le_succ w) stream port high low bounded fits
  bank.wordTarget (RuntimeBank.Initialization.windowLayout w) wires frame.lowWord
    frame.low.targetDistinct

private lemma runtime_query_result_matches_full_wires (index : Fin w) :
    let frame := Window.unlookup (Nat.le_succ w) stream port high low bounded fits
    let full := frame.prepend (RuntimeWorkspace.encoding w)
    let target := runtimeQueryResultTarget stream port high low bounded fits bank wires
    (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wire
        (full.result.bit index).wire =
      target.layout.wire (target.position index) := by
  let frame := Window.unlookup (Nat.le_succ w) stream port high low bounded fits
  exact bank.wordTarget_sameTargets (RuntimeBank.Initialization.windowLayout w) wires
    frame.result frame.resultDistinct index

private lemma runtime_query_low_matches_full_wires (index : Fin (2 ^ low)) :
    let frame := Window.unlookup (Nat.le_succ w) stream port high low bounded fits
    let full := frame.prepend (RuntimeWorkspace.encoding w)
    let target := runtimeQueryLowTarget stream port high low bounded fits bank wires
    (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wire
        (full.lowWord.bit index).wire =
      target.layout.wire (target.position index) := by
  let frame := Window.unlookup (Nat.le_succ w) stream port high low bounded fits
  exact bank.wordTarget_sameTargets (RuntimeBank.Initialization.windowLayout w) wires
    frame.lowWord frame.low.targetDistinct index

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
