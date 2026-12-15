/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.BinaryLabelEncoding
import all QuantumAlg.Components.Classical.Model.BitWord
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Circuit
import all QuantumAlg.Components.Encoded.Circuit.Stored.Phase
import all QuantumAlg.Components.GateModel.Algorithm
import all QuantumAlg.Core.Algorithm.ClassicalOp
import all QuantumAlg.Core.Algorithm.ExecutionState
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.Kind
import all QuantumAlg.Core.Base.Accounting.Shape
import all QuantumAlg.Core.Base.Classical.Oracle
import all QuantumAlg.Core.Base.Gate.Basic
import all QuantumAlg.Core.Base.Gate.Unitary
import all QuantumAlg.Core.Base.Layout.Quantum
import all QuantumAlg.Core.Base.Layout.Qubit
import all QuantumAlg.Core.Base.Model
import all QuantumAlg.Core.Base.Oracle.Model
import all QuantumAlg.Core.Base.Register
import all QuantumAlg.Core.Base.State.Density
import all QuantumAlg.Core.Base.Tensor.Certified
import all QuantumAlg.Core.Base.UnitaryCircuit
import all QuantumAlg.Core.Base.UnitaryCircuit.Construction
import all QuantumAlg.Core.Execution.Circuit
import all QuantumAlg.Core.Execution.Instrument.Execution
import all QuantumAlg.Core.Execution.Instrument.Native
import all QuantumAlg.Core.Execution.Interpret
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Measurement.Sequence
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.Store
import all QuantumAlg.Core.Execution.Store.Ext
import all QuantumAlg.Core.Execution.Store.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Record.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Reset
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Columns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Parameters

/-! # Complete actual native CQ execution with every retained classical coordinate. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
open scoped BigOperators
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

private lemma full_call_scratch_mask_free {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) :
    physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys := by
  change physical.scratch.key ∉ [physical.results.mask.key]
  intro occupied
  have same := List.mem_singleton.mp occupied
  have shapes := CStorageRef.storageRef_shape_eq_of_key physical.scratch.toCStorageRef
    physical.results.mask.toCStorageRef same
  cases shapes

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
open scoped BigOperators
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

lemma original_call_parameter_blocks {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (physical.code (services := services) .division).Path))) :
    (((physical.code .division).execute environment Reference state).block result).matrix =
      ∑ original : Call.Record.StageInput (ctx := ctx) (services := services) History,
        ∑ outcome : Call.ResetOutcome (services := services) physical.frame,
          if Call.Record.stageCompleteRecord physical.frame
              (Call.Sparse.Blocks.head physical .division)
              (Call.Sparse.Blocks.last physical .division)
              (physical.beforeRecord .division) (physical.tailRecord .division)
              original outcome = result then
            Call.Sparse.Division.branch physical environment Reference original outcome *
              (state.block original).matrix *
              (Call.Sparse.Division.branch physical environment Reference original
                outcome).conjTranspose
          else 0 := by
  have actual := Call.Sparse.Blocks.actual_code_blocks physical
    (full_call_scratch_mask_free physical) .division environment Reference state result
  refine actual.trans ?_
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcome _
  split_ifs <;> rfl

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit
open scoped BigOperators
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

lemma original_native_parameter_blocks {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (physical.native (services := services) program).Path))) :
    (((physical.native program).execute environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History), ∑ outcome : Unit,
        if Instrument.retainedRecord
            (fun store (_ : Unit) => physical.nativeRecord program store) original outcome =
              result then
          (UnitaryOperator.prodTensor (physical.nativeOperator program environment original.1)
              (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
            (state.block original).matrix *
            (UnitaryOperator.prodTensor (physical.nativeOperator program environment original.1)
              (1 : UnitaryOperator Reference) :
                HilbertOperator (ctx.register.prod Reference)).conjTranspose
        else 0 := by
  have native := Instrument.CQ.native_retained_block_matrix
    (allowAllocation := false) (operations := BitWord.model)
    (StoredPhase.nativeAt (encoding := encoding capacity) (QubitLayout.canonical _)
      physical.sameWires program) environment Reference state result
  refine native.trans ?_
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcome _
  cases outcome
  split_ifs with first second second
  · rfl
  · exact (second first).elim
  · exact (first second).elim
  · rfl

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
