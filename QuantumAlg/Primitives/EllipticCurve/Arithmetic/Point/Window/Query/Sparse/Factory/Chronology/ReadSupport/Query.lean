/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Basic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Unlookup.Store.Preservation

/-! # The same six sparse query records preserve the lifted caller inputs -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit.WindowLookup Query.Sparse.Source.PreparedReset
open Query.Sparse.Sequence.BankScopeProgramData

noncomputable section

private lemma query_record_preserves_input
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Inputs capacity ctx)
    (occurrence : Fin 6) {services : ClassicalOracleModel}
    {shape : CShape} (read : CInputRef ctx shape)
    (outputFree : ∀ index, (source.output index).key ∉ read.storageKeys)
    (maskFree : source.mask.key ∉ read.storageKeys)
    (parityFree : ∀ index, (source.parity index).key ∉ read.storageKeys)
    (temporaryFree : source.temporary.key ∉ read.storageKeys) (store : Store ctx)
    (outcome : source.Outcome (services := services) occurrence) :
    (source.record params within occurrence store outcome).1.read read = store.read read := by
  let setup := source.parameters occurrence
  exact RuntimeUnlookup.record_read_input setup.frame setup.physical source.sameWires source.output
    source.mask source.parity source.temporary (RuntimeTable.splitInputs setup.source) read
    outputFree maskFree parityFree temporaryFree store outcome

attribute [local irreducible] Query.Sparse.Inputs.code Query.Sparse.Inputs.record
  Query.Sparse.Inputs.operator

private def SparseQueryRecordMatrices
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Inputs capacity ctx)
    (occurrence : Fin 6) {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) : Prop :=
  let code := source.code params within (services := services) occurrence
  let record := source.record params within (services := services) occurrence
  ∀ returned : Store ctx × (services.HiddenState × (History × code.Path)),
    ((code.execute environment Reference state).block returned).matrix =
      recordedReadoutMatrices (Instrument.retainedRecord record)
        (fun original outcome => source.operator params within occurrence environment Reference
          original.1 outcome) (fun original => (state.block original).matrix) returned

private lemma sparse_query_record_matrices
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Inputs capacity ctx)
    (occurrence : Fin 6) {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    SparseQueryRecordMatrices within source occurrence environment Reference state := by
  intro returned
  have exactFormula := source.one_blocks params within occurrence environment Reference state
    returned
  dsimp only [recordedReadoutMatrices]
  exact exactFormula.trans (Execution.sum_condition_decisions _ _ _ _)

private lemma sparse_query_preserves_reads
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Inputs capacity ctx)
    (occurrence : Fin 6) {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment)
    {shape : CShape} (read : CInputRef ctx shape) (valid : shape.Value → Prop)
    (outputFree : ∀ index, (source.output index).key ∉ read.storageKeys)
    (maskFree : source.mask.key ∉ read.storageKeys)
    (parityFree : ∀ index, (source.parity index).key ∉ read.storageKeys)
    (temporaryFree : source.temporary.key ∉ read.storageKeys)
    : CircuitReadSupport environment read valid
      (source.code params within (services := services) occurrence) := by
  intro Reference History _ state supported
  let code := source.code params within (services := services) occurrence
  let final := code.execute environment Reference state
  let record := source.record params within (services := services) occurrence
  let operator (original : Store ctx × (services.HiddenState × History))
      (outcome : source.Outcome (services := services) occurrence) :=
    source.operator params within occurrence environment Reference original.1 outcome
  exact recorded_matrices_read_support read valid state final
    (Instrument.retainedRecord record) operator
    (sparse_query_record_matrices within source occurrence environment Reference state)
    (fun original outcome => query_record_preserves_input within source occurrence read
      outputFree maskFree parityFree temporaryFree original.1 outcome) supported

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
