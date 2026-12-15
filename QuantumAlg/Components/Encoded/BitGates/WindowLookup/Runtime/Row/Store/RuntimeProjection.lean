/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Phase.Word
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Parity.Row.Values
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Semantics
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Row
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Row.Execution
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Execution.Store

/-! # Store projection of the actual runtime row record -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeRow

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  {wordWidth columns : Nat}

/-- The actual runtime row's returned Store before the physical phase. -/
def runtimeRowStore (measured : CInputRef ctx (.bits wordWidth))
    (parity : Fin columns → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)
    (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth))
    (indices : List (Fin columns)) (store : Store ctx) : Store ctx :=
  (rowRecord (oracles := oracles) (services := services)
    measured parity temporary table indices store).1

/-- The next actual runtime column receives this column's true returned Store. -/
lemma runtimeRowStore_cons (measured : CInputRef ctx (.bits wordWidth))
    (parity : Fin columns → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)
    (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth))
    (index : Fin columns) (rest : List (Fin columns)) (store : Store ctx) :
    runtimeRowStore (oracles := oracles) (services := services)
      measured parity temporary table (index :: rest) store =
      runtimeRowStore (oracles := oracles) (services := services)
        measured parity temporary table rest
        (RuntimeParity.record (oracles := oracles) (services := services)
          (parity index) temporary (RuntimeParity.inputs (table index) measured) store).1 := rfl

/-- The actual phase keeps all existing storage from the chronological paid row. -/
lemma rowCircuitRecord_store (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (measured : CInputRef ctx (.bits wordWidth))
    (parity : Fin columns → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)
    (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth))
    (target : Word encoding columns)
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (selector : EncodedBit encoding)
    (outside : ∀ index, selector.wire ≠ (target.bit index).wire) (height : Nat)
    (store : Store ctx) :
    (rowCircuitRecord (oracles := oracles) (services := services) physical sameWires
      measured parity temporary table target distinct selector outside height store).1 =
      runtimeRowStore (oracles := oracles) (services := services)
        measured parity temporary table (List.ofFn fun index : Fin columns => index) store := rfl

/-- The actual selected phase uses the stored mask in the returned row Store. -/
lemma actualOperator_eq_maskPhase (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (measured : CInputRef ctx (.bits wordWidth))
    (parity : Fin columns → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)
    (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth))
    (target : Word encoding columns)
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (selector : EncodedBit encoding)
    (outside : ∀ index, selector.wire ≠ (target.bit index).wire) (height : Nat)
    (environment : oracles.Interpretation) (store : Store ctx) :
    actualOperator (services := services) physical sameWires measured parity temporary table
      target distinct selector outside height environment store =
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (wordMaskParityPhaseProgram physical oracles target distinct selector outside
          (MaskParity.storedConstant ((runtimeRowStore (oracles := oracles) (services := services)
            measured parity temporary table (List.ofFn fun index : Fin columns => index)
              store).read (MaskParity.rowInput parity))) height)).matrix environment := rfl

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeRow
