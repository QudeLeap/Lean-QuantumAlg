/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.Sparse.Parameters
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Controlled.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Clean.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Size

/-! # Exact P-256 counts of the actual parameterized sparse native kernel -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.SparseInstance
namespace KernelNumbers
noncomputable section
open EncodedBit GateSpec

/-- Both high-bit carry passes have a total of 254 selected positions. -/
lemma carry_high_count : Arithmetic.Sparse.ModularAddition.carryHighCount parameters = 254 := by
  decide +kernel

private lemma suffix_toffolis : Arithmetic.Sparse.ModularAddition.termsToffolis parameters =
    6572 := by
  decide +kernel

private lemma suffix_cnots : Arithmetic.Sparse.ModularAddition.termsCNOTs parameters = 512 := by
  decide +kernel

lemma ordinary_addition_toffoli :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (Arithmetic.Sparse.ModularAddition.additionProgram parameters).eventCost = 15748 := by
  rw [Arithmetic.Sparse.ModularAddition.symbolic_toffoli parameters (by decide) (by decide),
    suffix_toffolis]
  rfl

lemma addition_toffoli :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (Arithmetic.Sparse.ModularAddition.Controlled.controlledAdditionProgram
        parameters).eventCost = 52346 := by
  rw [Arithmetic.Sparse.ModularAddition.Controlled.controlledAddition_toffoli_eq,
    Arithmetic.Sparse.ModularAddition.symbolic_cnot, ordinary_addition_toffoli,
    suffix_cnots, carry_high_count]
  rfl

lemma addition_cnot :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (Arithmetic.Sparse.ModularAddition.Controlled.controlledAdditionProgram
        parameters).eventCost = 508 := by
  rw [Arithmetic.Sparse.ModularAddition.Controlled.controlledAddition_cnot_count,
    carry_high_count]

lemma addition_single :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (Arithmetic.Sparse.ModularAddition.Controlled.controlledAdditionProgram
        parameters).eventCost = 0 :=
  Arithmetic.Sparse.ModularAddition.Controlled.controlledAddition_x_count parameters

lemma addition_length :
    (Arithmetic.Sparse.ModularAddition.Controlled.controlledAdditionGates parameters).length =
      52854 := by
  have duration :=
    Arithmetic.Sparse.ModularAddition.Controlled.controlledAddition_symbolic_quantumTime
      parameters (by decide) (by decide)
  rw [carry_high_count, suffix_toffolis, suffix_cnots] at duration
  have actual := GateSpec.programList_quantumTime
    (QubitLayout.canonical
      (Arithmetic.Sparse.ModularAddition.Controlled.selectorEncoding parameters).width)
    OracleModel.empty
    (Arithmetic.Sparse.ModularAddition.Controlled.controlledAdditionGates parameters)
  exact actual.symm.trans duration

lemma doubling_toffoli (odd : Arithmetic.Sparse.modulus parameters % 2 = 1) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (Arithmetic.Sparse.Doubling.doublingProgram parameters odd).eventCost = 18267 :=
  (Arithmetic.Sparse.Doubling.doubling_count parameters odd .toffoli).trans
    (by decide +kernel)

lemma doubling_cnot (odd : Arithmetic.Sparse.modulus parameters % 2 = 1) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (Arithmetic.Sparse.Doubling.doublingProgram parameters odd).eventCost = 2179 :=
  (Arithmetic.Sparse.Doubling.doubling_count parameters odd .cnot).trans
    (by decide +kernel)

lemma doubling_single (odd : Arithmetic.Sparse.modulus parameters % 2 = 1) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (Arithmetic.Sparse.Doubling.doublingProgram parameters odd).eventCost = 508 :=
  (Arithmetic.Sparse.Doubling.doubling_count parameters odd .singleQubit).trans
    (by decide +kernel)

lemma doubling_length (odd : Arithmetic.Sparse.modulus parameters % 2 = 1) :
    (Arithmetic.Sparse.Doubling.doublingGates parameters odd).length = 20954 := by
  have literal := GateSpec.primitiveEventCount_programList
    (layout := QubitLayout.canonical (Arithmetic.Sparse.ModularAddition.encoding parameters).width)
    (oracles := OracleModel.empty) (Arithmetic.Sparse.Doubling.doublingGates parameters odd)
  have counted : GateSpec.primitiveEventCount
      (Arithmetic.Sparse.Doubling.doublingProgram parameters odd) = 20954 := by
    rw [GateSpec.primitiveEventCount, doubling_single, doubling_cnot, doubling_toffoli]
  exact literal.symm.trans counted

/-- Both stored Horner trees use the same two physical gate lists. Substitute their proved
lengths before evaluating the distinct product and saved-square recurrences. -/
lemma horner_size_formula (odd : Arithmetic.Sparse.modulus parameters % 2 = 1)
    (cost : Nat → Nat → Nat → Nat) :
    cost (Arithmetic.Sparse.width parameters) (Arithmetic.Sparse.Horner.selectedSize parameters)
      (Arithmetic.Sparse.Horner.doubledSize parameters odd) = cost 256 105713 41909 := by
  have selected := congrArg (fun n : Nat => 2 * (n + 2) + 1) addition_length
  have double := congrArg (fun n : Nat => 2 * n + 1) (doubling_length odd)
  exact congrArg₂ (cost 256) selected double

/-- Each selected addition pays for its control. Only 255 doublings intervene. -/
private def productCount (control add double : Nat) : Nat :=
  Arithmetic.Sparse.width parameters * (add + control) +
    (Arithmetic.Sparse.width parameters - 1) * double

private def productGate (c : AlgorithmGate.Coordinate) : Nat → Nat → Nat :=
  productCount (if c = .toffoli then 2 else 0)

lemma horner_toffoli (odd : Arithmetic.Sparse.modulus parameters % 2 = 1) :
    Arithmetic.Point.Native.SparseClean.Resources.count parameters odd .toffoli = 18059173 :=
  (congrArg₂ (productGate .toffoli) addition_toffoli (doubling_toffoli odd)).trans rfl

lemma horner_cnot (odd : Arithmetic.Sparse.modulus parameters % 2 = 1) :
    Arithmetic.Point.Native.SparseClean.Resources.count parameters odd .cnot = 685693 :=
  (congrArg₂ (productGate .cnot) addition_cnot (doubling_cnot odd)).trans rfl

lemma horner_single (odd : Arithmetic.Sparse.modulus parameters % 2 = 1) :
    Arithmetic.Point.Native.SparseClean.Resources.count parameters odd .singleQubit = 129540 :=
  (congrArg₂ (productGate .singleQubit) addition_single (doubling_single odd)).trans rfl

lemma horner_time (odd : Arithmetic.Sparse.modulus parameters % 2 = 1) :
    Arithmetic.Point.Native.SparseClean.Resources.time parameters odd = 18874406 :=
  (congrArg₂ (productCount 2) addition_length (doubling_length odd)).trans rfl

end
end KernelNumbers
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.SparseInstance
