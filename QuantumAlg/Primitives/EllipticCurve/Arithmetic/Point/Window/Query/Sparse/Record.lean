/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Columns
import all QuantumAlg.Core.Execution.Instrument.Execution
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record.Inputs

/-! # Complete same-store CQ records of the actual stored-array queries -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse

noncomputable section
open Execution EncodedBit.WindowLookup
open scoped BigOperators
local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

namespace Inputs

variable {capacity : Nat} {ctx : RuntimeCtx .quantum} (input : Inputs capacity ctx)
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
  {services : ClassicalOracleModel}

def code (occurrence : Fin 6) :
    Circuit (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model services)
      ctx ctx false :=
  query params within input.stream input.highRemaining input.lowWidth input.bounded input.fits
    input.sameWires input.arrays input.output input.mask input.parity input.temporary occurrence

abbrev Outcome (occurrence : Fin 6) : Type :=
  (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := .empty)
    (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
    (resultReadouts (input.parameters occurrence).physical (input.parameters occurrence).sameWires
      (input.parameters occurrence).frame.result (input.parameters occurrence).output)).Path

def record (occurrence : Fin 6) (store : Store ctx)
    (outcome : input.Outcome (services := services) occurrence) :
    Store ctx × (input.code params within (services := services) occurrence).Path :=
  (input.parameters occurrence).insertedRecord (input.body params within occurrence) store outcome

def operator (occurrence : Fin 6)
    (environment :
      (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model services).Environment)
    (Reference : Register) (store : Store ctx)
    (outcome : input.Outcome (services := services) occurrence) :
    HilbertOperator (ctx.register.prod Reference) :=
  (input.parameters occurrence).insertedBranchOperator (input.body params within occurrence)
    store outcome environment.quantum Reference

lemma one_blocks (occurrence : Fin 6)
    (environment :
      (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (input.code params within (services := services) occurrence).Path))) :
    (((input.code params within occurrence).execute environment Reference state).block
      result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ outcome : input.Outcome (services := services) occurrence,
          if Instrument.retainedRecord (input.record params within occurrence)
              original outcome = result then
            input.operator params within occurrence environment Reference original.1 outcome *
              (state.block original).matrix *
              (input.operator params within occurrence environment Reference original.1
                outcome).conjTranspose
          else 0 := by
  refine (query_blocks params within input.stream input.highRemaining input.lowWidth
    input.bounded input.fits input.sameWires input.arrays input.output input.mask input.parity
    input.temporary occurrence environment Reference state result).trans ?_
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcome _
  split_ifs with first second second
  · rfl
  · exact (second first).elim
  · exact (first second).elim
  · rfl

lemma actual_firstTwo_blocks
    (environment :
      (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × ((input.code params within (services := services) 0).seq
        (input.code params within 1)).Path))) :
    ((((input.code params within 0).seq (input.code params within 1)).execute environment
      Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ firstOutcome : input.Outcome (services := services) 0,
          ∑ secondOutcome : input.Outcome (services := services) 1,
          if Instrument.retainedRecord
              (fun store outcomes => Instrument.sequenceRetainedRecord
                (input.code params within 0) (input.code params within 1)
                (input.record params within 0) (input.record params within 1)
                store outcomes.1 outcomes.2) original (firstOutcome, secondOutcome) = result then
            let branch := input.operator params within 1 environment Reference
                (input.record params within 0 original.1 firstOutcome).1 secondOutcome *
              input.operator params within 0 environment Reference original.1 firstOutcome
            branch * (state.block original).matrix * branch.conjTranspose
          else 0 := by
  exact Instrument.execute_sequenceRetainedBlocks
    (input.code params within 0) (input.code params within 1)
    (input.record params within 0) (input.record params within 1)
    (input.operator params within 0 environment) (input.operator params within 1 environment)
    environment (input.one_blocks params within 0 environment)
    (input.one_blocks params within 1 environment) Reference state result

end Inputs
end
end Point.Window.Query.Sparse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
