/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Recorded.Weight
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.EncodedPower

/-!
# Actual arithmetic outcome weights before one semiclassical readout

The complete recorded Power acts on a canonical source ket with a common
coefficient on all nonzero operators. Its actual arithmetic outcomes therefore
have total weight one before the downstream feedback and measurement.
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

noncomputable section

open Execution Execution.Instrument
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open MAU.Exponentiation.Gidney.Measured.Runtime
open scoped BigOperators

attribute [local instance] Classical.decEq

/-- All actual arithmetic outcomes contribute to the common-scalar weight.
Zero operators contribute zero even when their paths carry classical data. -/
lemma power_scalar_weight_sum (ctx : RuntimeCtx .quantum) (width : Nat)
    (sameWires : (Physical.qubits (width + 1)).toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (index : Nat) (environment : model.Environment)
    (original : Store ctx × model.HiddenState)
    (positive : 0 < (original.1.read modulus).toNat)
    (fitted : (original.1.read modulus).toNat ≤ 2 ^ (width + 1))
    (unit : (ZMod (original.1.read modulus).toNat)ˣ)
    (baseValue : (original.1.read base).toNat =
      (unit : ZMod (original.1.read modulus).toNat).val) :
    let child := Power.positiveActual (oracles := .empty) (services := .empty)
      (ctx := ctx) (Data := Physical.Registers (width + 1))
      (encoding := Physical.encoding (width + 1)) (width := width)
      (Physical.layout (width + 1)) (Physical.qubits (width + 1))
      sameWires base modulus index environment
    letI : Fintype child.1 := child.2.1
    (∑ outcome : child.1, if child.2.2.operator original outcome = 0 then 0 else
      ‖EncodedPower.powerScalar ctx width base modulus index environment original‖ ^ 2) = 1 := by
  dsimp only
  let child := Power.positiveActual (oracles := .empty) (services := .empty)
    (ctx := ctx) (Data := Physical.Registers (width + 1))
    (encoding := Physical.encoding (width + 1)) (width := width)
    (Physical.layout (width + 1)) (Physical.qubits (width + 1))
    sameWires base modulus index environment
  let : Fintype child.1 := child.2.1
  let source : Fin (2 ^ (width + 1)) := ⟨0, by positivity⟩
  let ket := EncodedPower.wordKet ctx (width + 1) sameWires (Qubits 0) 0 source 0
  have ketNorm : ‖ket‖ = 1 := NormalizedVector.norm_ket _
  have sourceBound : source.val < (original.1.read modulus).toNat := positive
  have complete := child.2.2.recorded_sum_norm_sq (Qubits 0) (History := Unit)
    (Classical.decEq _) (original.1, (original.2, ())) ket ketNorm.le
  have action := EncodedPower.power_word_ket ctx width sameWires base modulus index environment
    original positive fitted unit baseValue
  calc
    _ = ∑ outcome : child.1,
        ‖(referenceLift (Qubits 0) (child.2.2.operator original outcome)).applyVec ket‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro outcome _
      change (if child.2.2.operator original outcome = 0 then (0 : ℝ) else
          ‖EncodedPower.powerScalar ctx width base modulus index environment original‖ ^ 2) =
        ‖(referenceLift (Qubits 0) (child.2.2.operator original outcome)).applyVec ket‖ ^ 2
      by_cases zero : child.2.2.operator original outcome = 0
      · have zeroAction :
            (referenceLift (Qubits 0) (0 : HilbertOperator ctx.register)).applyVec ket = 0 := by
          ext coordinate
          simp [HilbertOperator.applyVec_apply, referenceLift]
        simp only [zero, ite_true, zeroAction, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      · rcases action outcome with absent | applied
        · exact (zero absent).elim
        have imageNorm :
            ‖EncodedPower.imageKet ctx (width + 1) sameWires (Qubits 0)
              (original.1.read modulus).toNat positive fitted unit index 0 source 0‖ = 1 :=
          NormalizedVector.norm_ket _
        simp only [zero, ite_false]
        have image := applied (Qubits 0) 0 source 0 sourceBound
        change (referenceLift (Qubits 0) (child.2.2.operator original outcome)).applyVec ket =
          EncodedPower.powerScalar ctx width base modulus index environment original •
            EncodedPower.imageKet ctx (width + 1) sameWires (Qubits 0)
              (original.1.read modulus).toNat positive fitted unit index 0 source 0 at image
        rw [image, norm_smul, imageNorm, mul_one]
    _ = ‖ket‖ ^ 2 := complete
    _ = 1 := by rw [ketNorm, one_pow]

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
