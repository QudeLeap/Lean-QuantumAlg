/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Semantics
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readout

/-!
# Full physical Kraus matrices of the direct outcome reset

The exact branch operator is its actual H layer, same-wire measurement
projector, and outcome-controlled native mask. It agrees with the packed
reset's full matrix, including phase. The CQ equation retains the new real
parallel correction path rather than discarding or replacing its history.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage

open Execution EncodedBit.WindowLookup Gate.ClassicalMask
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

namespace ResultFrame

variable {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}
  {oracles : OracleModel} {services : ClassicalOracleModel}

/-- The actual full-branch direct mask, measurement projector and original H layer. -/
def directWordKraus (frame : ResultFrame ctx width) (owned : OwnedTarget ctx width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective (fun index => (word.bit index).wire))
    (store : Store ctx)
    (path : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts physical sameWires word frame.output)).Path)
    (environment : oracles.Interpretation) (Reference : Register) :
    HilbertOperator (Register.prod ctx.register Reference) :=
  (UnitaryOperator.prodTensor
    (frame.directWordCorrection (services := services) owned physical sameWires word
      store path environment)
    (1 : UnitaryOperator Reference) : HilbertOperator (Register.prod ctx.register Reference)) *
    Circuit.measurementPathProjector (gates := AlgorithmGate.model) (oracles := oracles)
      (operations := BitWord.model) (services := services) (allowAllocation := false)
      (resultReadouts physical sameWires word frame.output) Reference path *
    (UnitaryOperator.prodTensor
      ((unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (wordHadamardProgram physical oracles word distinct)).matrix environment)
      (1 : UnitaryOperator Reference) : HilbertOperator (Register.prod ctx.register Reference))

/-- Each actual branch retains the previous exact Kraus matrix, with no phase quotient. -/
lemma directWordKraus_eq (frame : ResultFrame ctx width) (owned : OwnedTarget ctx width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective (fun index => (word.bit index).wire))
    (sameTargets : ∀ index, physical.toQuantum.wire (word.bit index).wire =
      owned.layout.wire (owned.position index))
    (store : Store ctx)
    (path : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts physical sameWires word frame.output)).Path)
    (environment : oracles.Interpretation) (Reference : Register) :
    frame.directWordKraus (services := services) owned physical sameWires word distinct
        store path environment Reference =
      measuredWordKraus (services := services) physical sameWires word distinct
        frame.output frame.mask store path environment Reference := by
  unfold directWordKraus measuredWordKraus
  rw [frame.directWordCorrection_matrix owned physical sameWires word distinct sameTargets]

/-- Every real output block sums all original overwrite fibers with the actual direct operator. -/
lemma directReset_block_matrix (frame : ResultFrame ctx width) (owned : OwnedTarget ctx width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective (fun index => (word.bit index).wire))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState × (History ×
      (frame.directReset (oracles := oracles) (services := services)
        owned physical sameWires word distinct).Path)))
    (row column : (Register.prod ctx.register Reference).Index) :
    (((frame.directReset owned physical sameWires word distinct).execute environment Reference
      state).block result).matrix row column =
      ∑ original : Store ctx × (services.HiddenState × History), ∑ path,
        if frame.directWordRecord owned physical sameWires word distinct original path =
            result then
          (frame.directWordKraus owned physical sameWires word distinct original.1 path
            environment.quantum Reference * (state.block original).matrix *
            (frame.directWordKraus owned physical sameWires word distinct original.1 path
              environment.quantum Reference).conjTranspose) row column
        else 0 := by
  rw [directReset_execute, ExecutionState.mapClassical_block_matrix]
  simp only [Matrix.sum_apply, ExecutionState.applyUnitary_block]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro path _
  split_ifs
  · rw [ExecutionState.measureZ_block]
    simp only [ExecutionState.applyUnitary_block, DensityOperator.applyUnitary_matrix,
      ZMeasurement.branch, directWordKraus, Circuit.measurementPathProjector,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · rfl

end ResultFrame

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage
