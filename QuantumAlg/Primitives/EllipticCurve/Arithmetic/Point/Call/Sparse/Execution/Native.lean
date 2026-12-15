/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.GateModel.Algorithm
import all QuantumAlg.Core.Execution.Instrument.Execution
import all QuantumAlg.Core.Execution.Interpret
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Execution.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record
import all QuantumAlg.Util.Logic.Ite

/-! # Actual native retained records and operators at arbitrary prior histories

The two values interpret the same native component on the complete original Store,
oracle hidden state, prior History and native Path. The full component execution law
is proved internally from the actual native block theorem. It remains polymorphic in
the prior finite History so sequential callers can append their real first Path.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution
open scoped BigOperators
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

/-- The complete native record appends its actual Path and preserves every old coordinate. -/
def nativeRetainedRecord {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum)
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (outcome : Unit) :
    Store ctx × (services.HiddenState ×
      (History × (physical.native (services := services) program).Path)) :=
  Instrument.retainedRecord (ctx := ctx) (services := services)
    (Path := (physical.native (services := services) program).Path)
    (Outcome := Unit) (History := History)
    (fun (store : Store ctx) (_ : Unit) =>
      physical.nativeRecord (services := services) program store) original outcome

/-- The same physical native operator acts on the full unchanged external Reference. -/
def nativeRetainedOperator {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum)
    (environment : (Call.Control.model services).Environment) {History : Type}
    (Reference : Register) (original : Store ctx × (services.HiddenState × History))
    (_outcome : Unit) : HilbertOperator (ctx.register.prod Reference) :=
  (UnitaryOperator.prodTensor
    (physical.nativeOperator (services := services) program environment original.1)
    (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))

/-- The actual native interpreter has this full matrix law for every finite prior History. -/
lemma original_native_full_blocks {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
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
        if nativeRetainedRecord (services := services) physical program
            (History := History) original outcome = result then
          nativeRetainedOperator (services := services) physical program environment
              (History := History) Reference original outcome * (state.block original).matrix *
            (nativeRetainedOperator (services := services) physical program environment
              (History := History) Reference original outcome).conjTranspose
        else 0 := by
  dsimp (config := { instances := true }) only [nativeRetainedRecord, nativeRetainedOperator]
  have actual := original_native_parameter_blocks physical program environment Reference
    (History := History) state result
  refine actual.trans ?_
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcome _
  exact ite_decisions_irrel _ _ _ _

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
