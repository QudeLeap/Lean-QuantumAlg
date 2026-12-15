/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.FullRange.Register
import all QuantumAlg.Util.EllipticCurve.FullRange.Branch
import all QuantumAlg.Core.Base.Tensor.Certified
import all QuantumAlg.Core.Base.Gate.Effect.Embedding
import all QuantumAlg.Core.Base.Gate.Effect.Unitary
import all QuantumAlg.Core.Execution.Measurement.Effect
import all QuantumAlg.Primitives.QFT.Mathematics

/-! # Certified Fourier readout effects on complete exponent registers -/

namespace QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

open scoped BigOperators ComplexOrder

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

/-- Packed Fourier frequencies, the complete evaluation output, and Reference. -/
abbrev outputRegister (width : Nat) (Output Reference : Register) : Register :=
  ((Qubits (width + width)).prod Output).prod Reference

/-- Retaining both complete source coordinates makes this embedding injective. -/
def oracleEmbedding (width : Nat) (Output : Register)
    (evaluate : Branch width → Output.Index) (Reference : Register) :
    ((Geometry.branchRegister width).prod Reference).Index →
      (outputRegister width Output Reference).Index :=
  fun label => ((prodEquiv label.1, evaluate label.1), label.2)

lemma oracleEmbedding_injective (width : Nat) (Output : Register)
    (evaluate : Branch width → Output.Index) (Reference : Register) :
    Function.Injective (oracleEmbedding width Output evaluate Reference) := by
  intro left right same
  apply Prod.ext
  · exact prodEquiv.injective (congrArg (fun label => label.1.1) same)
  · exact congrArg (fun label => label.2) same

/-- Two inverse Fourier matrices at the supplied width, with retained outputs. -/
def readoutOperator (width : Nat) (Output Reference : Register) :
    UnitaryOperator (outputRegister width Output Reference) :=
  UnitaryOperator.prodTensor
    (UnitaryOperator.prodTensor
      ((star (QFTOperator width)).tensor (star (QFTOperator width)))
      (1 : UnitaryOperator Output)) (1 : UnitaryOperator Reference)

/-- An event reads the complete emitted frequency pair and no retained label. -/
def readoutEvent (width : Nat) (Output : Register) (event : Branch width → Bool)
    (Reference : Register) : (outputRegister width Output Reference).Index → Bool :=
  fun label => event (prodEquiv.symm label.1.1)

/-- Certified event projector on the entire output basis. -/
def readoutEffect (width : Nat) (Output : Register) (event : Branch width → Bool)
    (Reference : Register) : Effect (outputRegister width Output Reference) where
  matrix := @ZMeasurement.projector (outputRegister width Output Reference)
    Bool (Classical.decEq Bool) (readoutEvent width Output event Reference) true
  positive := Matrix.PosSemidef.diagonal (by
    intro label
    dsimp only [Pi.zero_apply]
    split_ifs <;> simp)
  contractive vector := ZMeasurement.projector_applyVec_norm_le
    (R := outputRegister width Output Reference)
    (readoutEvent width Output event Reference) true vector

/-- The certified ideal observable on the full source and arbitrary Reference. -/
def branchEffect (width : Nat) (Output : Register)
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (Reference : Register) : Effect ((Geometry.branchRegister width).prod Reference) :=
  Effect.compress (oracleEmbedding width Output evaluate Reference)
    (oracleEmbedding_injective width Output evaluate Reference)
    (Effect.pullbackUnitary (readoutOperator width Output Reference)
      (readoutEffect width Output event Reference))

end

end QuantumAlg.EllipticCurve.FullRange.FreeWidth
