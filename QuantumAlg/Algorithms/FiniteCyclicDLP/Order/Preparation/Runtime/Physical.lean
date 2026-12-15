/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Native
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Prefix
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Separated.Placement
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Suffix
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Wire
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement.Composition

/-! # Preserve the actual source addresses when padding to the public exponent width -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open UnitaryCircuit

noncomputable section

private def singletonPort {width : Nat} (wire : Fin width) : Fin 1 ↪ Fin width :=
  ⟨fun _ => wire, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The actual single-wire binary source expression uses the same one physical port. -/
lemma onBinaryWire_matrix_operatorAt {gates : GateModel} {oracles : OracleModel}
    {width : Nat} (wire : Fin width)
    (body : UnitaryCircuit gates oracles (binaryLayout 1)) (environment : oracles.Interpretation) :
    (onBinaryWire wire body).matrix environment =
      operatorAt (binaryLayout 1) (binaryLayout width) (singletonPort wire) (fun _ => rfl)
        (body.matrix environment) := by
  let placed := (binarySuffixEmbedding wire.val 1).position.trans
    (binaryPrefixEmbedding (wire.val + 1) (width - wire.val - 1)).position
  unfold onBinaryWire
  apply cast_binary_operatorAt _ _ placed
  · intro index
    have zero : index.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ index.isLt)
    change wire.val + index.val = wire.val
    rw [zero, Nat.add_zero]
  · rw [prefix_operatorAt, suffix_operatorAt, operatorAt_compose]
    rfl

private def paddedPorts {count intrinsic ambient : Nat} (fits : intrinsic ≤ ambient)
    (ports : Fin count ↪ Fin intrinsic) : Fin count ↪ Fin ambient where
  toFun index := ⟨ambient - intrinsic + (ports index).val, by
    have below := (ports index).isLt
    omega⟩
  inj' := by
    intro first second same
    apply ports.injective
    apply Fin.ext
    have values := congrArg Fin.val same
    change ambient - intrinsic + (ports first).val =
      ambient - intrinsic + (ports second).val at values
    omega

/-- The source padding shifts each actual physical port by the known ambient-prefix length. -/
lemma padHigh_matrix_operatorAt {gates : GateModel} {oracles : OracleModel}
    {count intrinsic ambient : Nat} (fits : intrinsic ≤ ambient)
    (ports : Fin count ↪ Fin intrinsic)
    (body : UnitaryCircuit gates oracles (binaryLayout intrinsic))
    (operator : UnitaryOperator (binaryLayout count).register)
    (environment : oracles.Interpretation)
    (actual : body.matrix environment =
      operatorAt (binaryLayout count) (binaryLayout intrinsic) ports (fun _ => rfl) operator) :
    (Native.padHigh fits body).matrix environment =
      operatorAt (binaryLayout count) (binaryLayout ambient) (paddedPorts fits ports)
        (fun _ => rfl) operator := by
  let shifted := ports.trans (binarySuffixEmbedding (ambient - intrinsic) intrinsic).position
  unfold Native.padHigh
  apply cast_binary_operatorAt _ _ shifted
  · intro index
    rfl
  · rw [suffix_operatorAt, actual, operatorAt_compose]
    rfl

/-- The same logical exponent lands at the same physical address in the padded bank. -/
lemma paddedLittleEndian_value {intrinsic ambient : Nat} (fits : intrinsic ≤ ambient)
    (bit : Fin intrinsic) :
    ambient - intrinsic + (WireAddress.littleEndianWire bit).val = ambient - 1 - bit.val := by
  change ambient - intrinsic + (intrinsic - 1 - bit.val) = ambient - 1 - bit.val
  have inside := bit.isLt
  omega


private lemma singleQubitAt_samePort {count : Nat} (layout : QuantumLayout count)
    {oracles : OracleModel} (environment : oracles.Interpretation)
    (gate : UnitaryOperator (Qubits 1)) {left right : Fin count} (same : left = right)
    (leftQubit : (layout.wire left).dimension = 2)
    (rightQubit : (layout.wire right).dimension = 2) :
    (Gate.singleQubitAt layout oracles gate left leftQubit).matrix environment =
      (Gate.singleQubitAt layout oracles gate right rightQubit).matrix environment := by
  subst right
  rfl

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
