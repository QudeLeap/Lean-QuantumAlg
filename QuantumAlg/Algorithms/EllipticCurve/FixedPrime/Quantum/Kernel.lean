/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Clean.Resources
import all QuantumAlg.Components.Encoded.BitGates.QuantumTime

/-! # Scalar charges of the two word operations repeated in a point update -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost

open EncodedBit Arithmetic.Sparse

noncomputable section

abbrev Charge := AlgorithmGate.Coordinate → Nat

def AdditionCost (params : Arithmetic.Sparse.Parameters) (charge : Charge) : Prop :=
  ∀ coordinate, ResourcePool.count (model := .quantum AlgorithmGate.model .empty)
    (.gate coordinate) (Arithmetic.Sparse.ModularAddition.Controlled.controlledAdditionProgram
      params).eventCost = charge coordinate

def duration (charge : Charge) : Nat :=
  charge .singleQubit + charge .cnot + charge .toffoli

structure Kernel where
  add : Charge
  double : Charge

structure Valid (p : Parameters) (k : Kernel) : Prop where
  add : AdditionCost p k.add
  double : ∀ (odd : modulus p % 2 = 1) (c : AlgorithmGate.Coordinate),
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate c)
      (Doubling.doublingProgram p odd).eventCost = k.double c

variable {p : Parameters} {k : Kernel}

lemma Valid.add_length (h : Valid p k) :
    (ModularAddition.Controlled.controlledAdditionGates p).length = duration k.add :=
  (GateSpec.primitiveEventCount_programList (QubitLayout.canonical _) .empty
    (ModularAddition.Controlled.controlledAdditionGates p)).symm.trans
    (congrArg₂ Nat.add (congrArg₂ Nat.add (h.add .singleQubit) (h.add .cnot)) (h.add .toffoli))

lemma Valid.double_length (h : Valid p k) (odd : modulus p % 2 = 1) :
    (Doubling.doublingGates p odd).length = duration k.double :=
  (GateSpec.primitiveEventCount_programList (QubitLayout.canonical _) .empty
    (Doubling.doublingGates p odd)).symm.trans
    (congrArg₂ Nat.add (congrArg₂ Nat.add (h.double odd .singleQubit) (h.double odd .cnot))
      (h.double odd .toffoli))

def Kernel.selected (cost : Kernel) (c : AlgorithmGate.Coordinate) : Nat :=
  cost.add c + if c = .toffoli then 2 else 0

def Kernel.product (cost : Kernel) (w : Nat) (c : AlgorithmGate.Coordinate) : Nat :=
  w * cost.selected c + (w - 1) * cost.double c

def Kernel.productTime (cost : Kernel) (w : Nat) : Nat :=
  w * (duration cost.add + 2) + (w - 1) * duration cost.double

lemma Valid.product (h : Valid p k) (odd : modulus p % 2 = 1) (c : AlgorithmGate.Coordinate) :
    Native.SparseClean.Resources.count p odd c = k.product (width p) c := by
  unfold Native.SparseClean.Resources.count
  rw [h.add c, h.double odd c]
  rfl

lemma Valid.productTime (h : Valid p k) (odd : modulus p % 2 = 1) :
    Native.SparseClean.Resources.time p odd = k.productTime (width p) := by
  unfold Native.SparseClean.Resources.time
  rw [h.add_length, h.double_length odd]
  rfl

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost
