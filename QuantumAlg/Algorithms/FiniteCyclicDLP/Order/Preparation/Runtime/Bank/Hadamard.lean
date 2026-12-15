/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Geometry
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Hadamard.Source

/-! # The actual selected native H layer equals the original physical suffix layer -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution UnitaryCircuit

noncomputable section

private lemma filter_prefix_fin {prefixWidth ambient : Nat} (fits : prefixWidth ≤ ambient) :
    ((List.ofFn (id : Fin ambient → Fin ambient)).filter
      (fun bit => decide (bit.val < prefixWidth))) =
        List.ofFn (Fin.castLE fits) := by
  let before : Fin ambient → Fin ambient → Prop := (· < ·)
  let _ : Std.Irrefl before := ⟨fun bit => lt_irrefl bit⟩
  let _ : Std.Antisymm before := ⟨fun _ _ lt ge => False.elim ((not_lt_of_ge ge.le) lt)⟩
  have all : (List.ofFn (id : Fin ambient → Fin ambient)).Pairwise before :=
    List.pairwise_ofFn.mpr (fun _ _ ordered => ordered)
  have low : (List.ofFn (Fin.castLE fits)).Pairwise before :=
    List.pairwise_ofFn.mpr (fun _ _ ordered => ordered)
  apply (all.filter _).eq_of_mem_iff low
  intro bit
  rw [List.mem_filter, List.mem_ofFn', List.mem_ofFn', Set.mem_range, Set.mem_range]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨_, below⟩
    exact ⟨⟨bit.val, below⟩, Fin.ext rfl⟩
  · rintro ⟨lowBit, rfl⟩
    exact ⟨⟨_, rfl⟩, lowBit.isLt⟩

private lemma maskedProduct_cutoff {n count low : Nat} (layout : QuantumLayout n)
    (oracles : OracleModel) (gate : UnitaryOperator (Qubits 1))
    (position : Fin count → Fin n) (qubit : ∀ bit, (layout.wire (position bit)).dimension = 2)
    (fits : low ≤ count) (environment : oracles.Interpretation) :
    Gate.maskedProduct layout oracles gate position qubit (fun bit => decide (bit.val < low))
      environment =
      Gate.maskedProduct layout oracles gate (fun bit => position (bit.castLE fits))
        (fun bit => qubit (bit.castLE fits)) (fun _ => true) environment := by
  let native (bit : Fin count) :=
    (Gate.singleQubitAt layout oracles gate (position bit) (qubit bit)).matrix environment
  unfold Gate.maskedProduct
  have same : List.ofFn (fun bit => if decide (Fin.val bit < low) then native bit else 1) =
      (List.ofFn (id : Fin count → Fin count)).map
        (fun bit => if decide (bit.val < low) then native bit else 1) := by
    rw [List.map_ofFn]
    rfl
  change (List.ofFn (fun bit => if decide (Fin.val bit < low) then native bit else 1)).foldr
    (fun gate later => later * gate) 1 = _
  rw [same, strip_idle_X, filter_prefix_fin fits, List.map_ofFn]
  simp only [↓reduceIte]
  rfl

variable {ctx : RuntimeCtx .quantum} {width N : Nat} {oracles : OracleModel}
    (bank : Bank ctx width) (positive : 0 < N) (fits : N < 2 ^ (width + 1))

variable (placement : Fin (Intrinsic.width (OrderExpansion.canonical N positive)) ↪
      Fin ctx.systemCount)
    (dimensions : ∀ port, ((sourceLayout positive).wire port).dimension =
      (ctx.quantumLayout.wire (placement port)).dimension)
    (sameAddress : ∀ (runtimeBit : Fin (width + 1))
      (sourceBit : Fin (Intrinsic.width (OrderExpansion.canonical N positive))),
      runtimeBit.val = sourceBit.val →
        bank.position runtimeBit = placement (WireAddress.littleEndianWire sourceBit))
    (environment : oracles.Interpretation)

include fits dimensions sameAddress in
/-- The genuine source suffix H has the same physical ordered mask as the paid layer. -/
lemma Bank.source_lowHadamards_eq_maskedProduct :
    let expansion := OrderExpansion.canonical N positive
    operatorAt (sourceLayout positive) ctx.quantumLayout placement dimensions
      ((Intrinsic.lowHadamards oracles expansion).matrix environment) =
      Gate.maskedProduct ctx.quantumLayout oracles Gate.HOp bank.position bank.qubit
        (fun index => decide (index.val < expansion.first)) environment := by
  intro expansion
  let lowest := expansion.first
  let source := sourceLayout positive
  have fitsLow : lowest ≤ Intrinsic.width expansion :=
    (Intrinsic.ell_lt_width expansion ⟨0, expansion.count_pos⟩).le
  have fitsBook : lowest ≤ width + 1 :=
    (canonicalEll_below_capacity positive fits ⟨0, expansion.count_pos⟩).le
  let high := paddedPorts fitsLow (Function.Embedding.refl (Fin lowest))
  let layer := Gate.HadamardLayer.circuit oracles lowest
  have pad : (Intrinsic.lowHadamards oracles expansion).matrix environment =
      operatorAt (binaryLayout lowest) source high (fun _ => rfl)
        (layer.matrix environment) := by
    change (Native.padHigh fitsLow layer).matrix environment = _
    apply padHigh_matrix_operatorAt fitsLow (Function.Embedding.refl _) layer _ environment
    apply Subtype.ext
    funext row column
    rw [operatorAt_entry_of_surjective _ _ _ _ (fun index => ⟨index, rfl⟩)]
    rfl
  rw [pad, operatorAt_compose, Gate.HadamardLayer.circuit_eq_littleEndianProduct,
    Gate.maskedProduct_operatorAt, maskedProduct_cutoff _ _ _ _ _ fitsBook]
  apply Gate.maskedProduct_congr
  intro bit
  have original : high (WireAddress.littleEndianWire bit) =
      WireAddress.littleEndianWire (bit.castLE fitsLow) := by
    apply Fin.ext
    exact paddedLittleEndian_value fitsLow bit
  exact (congrArg placement original).trans (sameAddress _ _ rfl).symm

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
