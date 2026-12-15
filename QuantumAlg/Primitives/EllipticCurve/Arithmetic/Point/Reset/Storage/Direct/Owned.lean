/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Gates.ClassicalMask.Bank.Placement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Matrix

/-!
# Direct correction on the same word that is actually measured

The supplied word placement identifies the measured and corrected systems
inside one existing owned bank. The complete branch equation retains their
physical-wire correspondence.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage

open Execution Gate.ClassicalMask EncodedBit.WindowLookup
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

namespace ResultFrame

variable {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}
  {oracles : OracleModel} {services : ClassicalOracleModel}

/-- Measure and correct the same actual word of the supplied complete owned bank. -/
def ownedReset (frame : ResultFrame ctx width) (bank : OwnedBank ctx)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (word.bit index).wire)
    (positions : Fin width ↪ Fin bank.count)
    (placement : ∀ index, physical.toQuantum.wire (word.bit index).wire =
      bank.layout.wire (positions index)) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx false :=
  frame.directReset (bank.placedWordTarget physical word positions placement)
    physical sameWires word distinct

/-- A whole-bank instance supplies its derived placement to the same general reset circuit. -/
def wholeBankReset (frame : ResultFrame ctx width) (bank : OwnedBank ctx)
    (physical : QubitLayout encoding.width)
    (sameBank : physical.toQuantum.wires = bank.layout.wires)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (word.bit index).wire) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx false :=
  frame.ownedReset bank physical sameWires word distinct
    (bank.wordTarget physical sameBank word distinct).position
    (bank.wordTarget_sameTargets physical sameBank word distinct)

/-- Every complete branch has the exact reset Kraus matrix of that same original word. -/
lemma ownedReset_kraus (frame : ResultFrame ctx width) (bank : OwnedBank ctx)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (word.bit index).wire)
    (positions : Fin width ↪ Fin bank.count)
    (placement : ∀ index, physical.toQuantum.wire (word.bit index).wire =
      bank.layout.wire (positions index))
    (store : Store ctx)
    (path : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts physical sameWires word frame.output)).Path)
    (environment : oracles.Interpretation) (Reference : Register) :
    frame.directWordKraus (services := services)
        (bank.placedWordTarget physical word positions placement) physical sameWires word distinct
        store path environment Reference =
      measuredWordKraus (services := services) physical sameWires word distinct
        frame.output frame.mask store path environment Reference :=
  frame.directWordKraus_eq (oracles := oracles) (services := services)
    (bank.placedWordTarget physical word positions placement)
    physical sameWires word distinct
    (bank.placedWordTarget_sameTargets physical word positions placement)
    store path environment Reference

/-- Complete mixed-state blocks use that exact word equation and retain every actual record. -/
lemma ownedReset_block_matrix (frame : ResultFrame ctx width) (bank : OwnedBank ctx)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (word.bit index).wire)
    (positions : Fin width ↪ Fin bank.count)
    (placement : ∀ index, physical.toQuantum.wire (word.bit index).wire =
      bank.layout.wire (positions index))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState × (History ×
      (frame.ownedReset (oracles := oracles) (services := services)
        bank physical sameWires word distinct positions placement).Path)))
    (row column : (Register.prod ctx.register Reference).Index) :
    (((frame.ownedReset bank physical sameWires word distinct positions placement).execute
      environment Reference state).block result).matrix row column =
      ∑ original : Store ctx × (services.HiddenState × History), ∑ path,
        if frame.directWordRecord (oracles := oracles) (services := services)
            (bank.placedWordTarget physical word positions placement)
            physical sameWires word distinct original path = result then
          (measuredWordKraus (services := services) physical sameWires word distinct
              frame.output frame.mask original.1 path environment.quantum Reference *
            (state.block original).matrix *
            (measuredWordKraus (services := services) physical sameWires word distinct
              frame.output frame.mask original.1 path environment.quantum Reference).conjTranspose)
              row column
        else 0 := by
  have actual := frame.directReset_block_matrix (oracles := oracles) (services := services)
    (bank.placedWordTarget physical word positions placement) physical sameWires word distinct
    environment (Reference := Reference) (History := History) state result row column
  refine actual.trans ?_
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro path _
  simp only [frame.ownedReset_kraus (oracles := oracles) (services := services)
    bank physical sameWires word distinct positions placement]

end ResultFrame

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage
