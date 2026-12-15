/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Geometry
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Service
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Record
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.NativeModel
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Base.Oracle.Placement.Construction

/-! # Actual paid binary preparation and the original single quantum query -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution OrderPreparation.Runtime

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry}
  {left right caller : RuntimeCtx .quantum}
  {separate : RuntimeCtx.StorageDisjoint left right}
  {first : Bank left geometry.orderWidth} {second : Bank right geometry.orderWidth}
  (placement : BankPlacement separate first second caller)
  (inputs : Inputs geometry G caller)

local notation "sourceCode" =>
  twoBankPreparation (oracles := geometry.oracleModel) placement inputs.order
local notation "grant" => ClassicalFiniteGroupOracle.model G

/-- Both actual exponent preparations read the order from the supplied caller register. -/
def prepare {allowAllocation : Bool} : Circuit (geometry.model G) caller caller
    allowAllocation :=
  keepService grant sourceCode

private def prepareRecord (store : Store caller) :
    Store caller × (prepare (allowAllocation := false) placement inputs).Path :=
  keepServiceRecord grant sourceCode
    (twoBankPreparationRecord (oracles := geometry.oracleModel) placement inputs.order
      first.record second.record) store

private def prepareOperator (environment : (geometry.model G).Environment)
    (store : Store caller) : UnitaryOperator caller.register :=
  keepServiceOperator sourceCode
    (twoBankPreparationRecord (oracles := geometry.oracleModel) placement inputs.order
      first.record second.record)
    (twoBankPreparationOperator (oracles := geometry.oracleModel) placement inputs.order
      first.record (first.operator environment.quantum) (second.operator environment.quantum))
    store

/-- The exact paid D2 preparation acts on each incoming block without changing service state. -/
lemma prepare_actual (environment : (geometry.model G).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference ((geometry.model G).HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (prepare (allowAllocation := false) placement inputs)
      (prepareRecord placement inputs) (prepareOperator placement inputs environment)
      environment Reference state :=
  keepService_actual grant sourceCode _ _ environment
    (fun Ref {_} _ input => twoBankPreparation_actual (oracles := geometry.oracleModel)
      placement inputs.order ⟨environment.quantum, ()⟩ Ref input)
    Reference state

/-- The unique binary query keeps the legacy query event at the original wire placement. -/
def oracleWord (geometry : Geometry) :
    UnitaryCircuit (AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1)) geometry.oracleModel
      geometry.layout :=
  .query (OracleModel.Application.onPlacement geometry.oracleModel ()
    geometry.layout.signaturePlacement)

/-- The paid preparation followed by the original one-query stage on the actual caller bank. -/
def prepareQuery (sameWires : geometry.layout.wires = caller.quantumLayout.wires) :
    Circuit (geometry.model G) caller caller :=
  (prepare placement inputs).seq
    (.unitary (Execution.unitaryOfEqualWires geometry.layout caller.quantumLayout sameWires
      (oracleWord geometry)))

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
