/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Model.BitWord
import all QuantumAlg.Components.GateModel.Algorithm
import all QuantumAlg.Core.Base.Register
import all QuantumAlg.Core.Base.State.Density
import all QuantumAlg.Core.Execution.Circuit
import all QuantumAlg.Core.Execution.Instrument.Execution
import all QuantumAlg.Core.Execution.Instrument.Sequence.Blocks.Full
import all QuantumAlg.Core.Execution.Interpret
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.Store
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Execution.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Parameters

/-! # Actual native CQ sequencing on complete retained records

The native component consumes its true first output Store and appends its
actual Path after arbitrary prior History. Its internal full native equation
is the maintained native provider law. Concrete query interpreters consume
this theorem without importing another concrete query interpreter.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution
open scoped BigOperators
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

lemma original_sequence_native_blocks {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum)
    {Outcome : Type} [Fintype Outcome]
    (first : Circuit (Call.Control.model services) ctx ctx false)
    (record : {History : Type} → Store ctx × (services.HiddenState × History) → Outcome →
      Store ctx × (services.HiddenState × (History × first.Path)))
    (operator : {History : Type} → (Reference : Register) →
      Store ctx × (services.HiddenState × History) → Outcome →
        HilbertOperator (ctx.register.prod Reference))
    (environment : (Call.Control.model services).Environment)
    (firstEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)) result,
      ((first.execute environment Reference state).block result).matrix =
        ∑ original : Store ctx × (services.HiddenState × History), ∑ outcome : Outcome,
          if record original outcome = result then
            operator Reference original outcome * (state.block original).matrix *
              (operator Reference original outcome).conjTranspose
          else 0)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (first.seq (physical.native (services := services) program)).Path))) :
    ((((first.seq (physical.native program)).execute environment Reference state).block
      result).matrix) =
      ∑ original : Store ctx × (services.HiddenState × History), ∑ outcome : Outcome,
        ∑ nativeOutcome : Unit,
          if (let next := nativeRetainedRecord (services := services) physical program
                (record original outcome) nativeOutcome
              (next.1, (next.2.1, (next.2.2.1.1, (next.2.2.1.2, next.2.2.2))))) = result then
            (nativeRetainedOperator (services := services) physical program environment
                Reference (record original outcome) nativeOutcome *
              operator Reference original outcome) * (state.block original).matrix *
              (nativeRetainedOperator (services := services) physical program environment
                  Reference (record original outcome) nativeOutcome *
                operator Reference original outcome).conjTranspose
          else 0 := by
  exact Instrument.CQ.execute_sequenceFullBlocks (services := services)
    (FirstOutcome := Outcome) (SecondOutcome := Unit)
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
    (ctx := ctx) (allowAllocation := false) first (physical.native program) record
    (nativeRetainedRecord (services := services) physical program)
    operator
    (nativeRetainedOperator (services := services) physical program environment)
    environment firstEquation
    (original_native_full_blocks (services := services) physical program environment)
    Reference state result
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
