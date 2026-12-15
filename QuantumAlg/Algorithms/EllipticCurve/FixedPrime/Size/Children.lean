/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Call
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Normal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Stored sizes of the actual selected chain enable and normal children -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution EncodedBit

noncomputable section

private lemma enable_program_size_bound (capacity : Nat) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) :
    (Enable.program capacity stream width bounded).size ≤ 275 ∧
      (Enable.inverseProgram capacity stream width bounded).size ≤ 275 := by
  have gates : (Enable.gates capacity stream width bounded).length =
      Call.Control.transferWordLength width :=
    Enable.toggleGates_length (Enable.layout capacity stream width bounded)
  have length := Call.transfer_word_static_bound width bounded
  simp only [Enable.program, Enable.inverseProgram, GateSpec.gateSpec_programList_size,
    List.length_reverse, gates]
  omega

private def normalSize (w : Nat) : Nat :=
  2 * (2 * w + Word.OneDirtyLayout.gateCount (w + 1) + 1) + 1

private lemma normal_program_size (w : Nat) :
    (Chain.Normal.program w).size = normalSize w ∧
      (Chain.Normal.inverseProgram w).size = normalSize w := by
  change
    (GateSpec.programList (QubitLayout.canonical _) .empty (Chain.Normal.gates w)).size = _ ∧
    (GateSpec.programList (QubitLayout.canonical _) .empty
      (Chain.Normal.gates w).reverse).size = _
  simp only [GateSpec.gateSpec_programList_size, List.length_reverse, Chain.Normal.gates,
    Word.OneDirtyLayout.controlledNonzeroGates_length, normalSize, and_self]

open Arithmetic.Point

private structure NonQueryChildSizes where
  seed : Nat
  unseed : Nat
  enable : Nat
  clearEnable : Nat
  division : Nat
  multiplication : Nat
  subtractSquare : Nat
  normal : Nat
  clearNormal : Nat
  reflect : Nat

private def non_query_child_sizes
    {model : ExecutionModel} {context : RuntimeCtx model.kind}
    (original : Chain.Program.Children model context true) : NonQueryChildSizes :=
  let count (code : Circuit model context context true) : Nat := code.size
  { seed := count original.seed
    unseed := count original.unseed
    enable := count original.enable
    clearEnable := count original.clearEnable
    division := count original.division
    multiplication := count original.multiplication
    subtractSquare := count original.subtractSquare
    normal := count original.normal
    clearNormal := count original.clearNormal
    reflect := count original.reflect }

private def NonQueryChildSizes.total (sizes : NonQueryChildSizes) : Nat :=
  let preparation := sizes.seed + sizes.unseed
  let enables := 3 * (sizes.enable + sizes.clearEnable)
  let calls := sizes.division + sizes.multiplication
  let modes := sizes.normal + sizes.clearNormal
  let controls := enables + modes
  let updates := sizes.subtractSquare + sizes.reflect
  (preparation + controls) + (calls + updates)

private def six_scoped_query_sizes {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (query : Fin 6 → Circuit model ctx ctx true) : Nat :=
  let count (index : Fin 6) : Nat := (query index).size
  count 0 + count 1 + count 2 + count 3 + count 4 + count 5

private lemma chain_static_size {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (child : Chain.Program.Children model ctx true) :
    child.circuit.size =
      19 + six_scoped_query_sizes child.query + (non_query_child_sizes child).total := by
  rw [Chain.Program.Children.circuit_size]
  simp only [NonQueryChildSizes.total, non_query_child_sizes, six_scoped_query_sizes]
  omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
