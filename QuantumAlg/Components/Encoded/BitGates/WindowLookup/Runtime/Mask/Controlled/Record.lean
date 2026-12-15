/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-! # Retain each actual caller record through the complete selected mask operation -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskControlled

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx width)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes width)) (distinct : cells.Distinct)
  (selector : EncodedBit encoding) (target : Fin width → EncodedBit encoding)
  (outside : ∀ index, selector.wire ≠ (target index).wire) (height : Nat) (phase : Bool)

private def backCode :
    Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  MaskParallel.allocatedPass placement cells distinct height true phase

private def forwardCode :
    Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  MaskParallel.allocatedPass placement cells distinct height false phase

private def centerCode :
    Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  MaskPivot.code physical sameWires selector target outside (flags cells) phase

private def tailCode :
    Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  (centerCode physical sameWires cells selector target outside phase).seq
    (forwardCode placement cells distinct height phase)

private def centerRecord (store : Store ctx) : Store ctx × (centerCode (oracles := oracles)
  (services := services)
    physical sameWires cells selector target outside phase).Path :=
  MaskPivot.record physical sameWires selector target outside (flags cells) phase store

private def backRecord (store : Store ctx) : Store ctx ×
    (backCode (oracles := oracles) (services := services) placement cells distinct height
      phase).Path :=
  (store, MaskParallel.allocatedPath placement cells distinct height true phase store)

private def forwardRecord (store : Store ctx) : Store ctx × (forwardCode (oracles := oracles)
  (services := services)
      placement cells distinct height phase).Path :=
  (store, MaskParallel.allocatedPath placement cells distinct height false phase store)

private def tailRecord (store : Store ctx) : Store ctx × (tailCode (oracles := oracles)
  (services := services)
      physical sameWires placement cells distinct selector target outside height phase).Path :=
  Circuit.sequenceStoreRecord
    (centerCode physical sameWires cells selector target outside phase)
    (forwardCode placement cells distinct height phase)
    (centerRecord physical sameWires cells selector target outside phase)
    (forwardRecord placement cells distinct height phase) store

/-- Each path and actual intermediate store come from the original three child circuits. -/
def record (store : Store ctx) :
    Store ctx × (controlled (oracles := oracles) (services := services)
      physical sameWires placement cells distinct selector target outside height phase).Path :=
  Circuit.sequenceStoreRecord (backCode placement cells distinct height phase)
    (tailCode physical sameWires placement cells distinct selector target outside height phase)
    (backRecord placement cells distinct height phase)
    (tailRecord physical sameWires placement cells distinct selector target outside height phase)
    store

private def tailOperator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  MaskParallel.allocatedOperator (services := services) placement cells distinct height false phase
    environment (centerRecord (oracles := oracles) (services := services)
      physical sameWires cells selector target
      outside phase store).1 *
  MaskPivot.operator physical sameWires selector target outside (flags cells) phase
    environment store

/-- The selected native operator uses the first actual center and both actual passes. -/
def operator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  tailOperator (services := services) physical sameWires placement cells distinct selector target
    outside height phase environment store *
  MaskParallel.allocatedOperator (services := services) placement cells distinct height true phase
    environment store

/-- The whole positioned mask preserves all old history and arbitrary Reference columns. -/
lemma execute_record
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord
      (controlled physical sameWires placement cells distinct selector target outside height phase)
      (record physical sameWires placement cells distinct selector target outside height phase)
      (operator (services := services) physical sameWires placement cells distinct selector target
        outside height phase environment.quantum) environment Reference state := by
  have tailLaw (Ref : Register) {Prior : Type} [Fintype Prior]
      (previous : State ctx Ref (services.HiddenState × Prior)) :
      Circuit.ExecutesStoreUnitaryRecord
        (tailCode physical sameWires placement cells distinct selector target outside height phase)
        (tailRecord physical sameWires placement cells distinct selector target outside
          height phase)
        (tailOperator (services := services) physical sameWires placement cells distinct selector
          target outside
          height phase environment.quantum) environment Ref previous := by
    exact Circuit.execute_sequenceStoreUnitaryRecord
      (centerCode physical sameWires cells selector target outside phase)
      (forwardCode placement cells distinct height phase)
      (centerRecord physical sameWires cells selector target outside phase)
      (forwardRecord placement cells distinct height phase)
      (MaskPivot.operator physical sameWires selector target outside (flags cells) phase
        environment.quantum)
      (MaskParallel.allocatedOperator (services := services) placement cells distinct height false
        phase environment.quantum)
      environment
      (MaskPivot.execute_record physical sameWires selector target outside (flags cells) phase
        environment)
      (MaskParallel.allocatedPass_execute placement cells distinct height false phase environment)
      Ref previous
  exact Circuit.execute_sequenceStoreUnitaryRecord (backCode placement cells distinct height phase)
    (tailCode physical sameWires placement cells distinct selector target outside height phase)
    (backRecord placement cells distinct height phase)
    (tailRecord physical sameWires placement cells distinct selector target outside height phase)
    (MaskParallel.allocatedOperator (services := services) placement cells distinct height true
      phase environment.quantum)
    (tailOperator (services := services) physical sameWires placement cells distinct selector
      target outside height
      phase environment.quantum) environment
    (MaskParallel.allocatedPass_execute placement cells distinct height true phase environment)
    tailLaw Reference state

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskControlled
