/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Reference
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Coherent
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Outcomes
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Table
import all QuantumAlg.Core.Base.Gate.Columns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Setter
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Stages

/-! # Measured query on a complete basis label with a reference system -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
open Execution
noncomputable section

/-- The original paid readout amplitude multiplies the complete actual vector. -/
private def paidScaledVector {R : Register} (width : Nat) (vector : HilbertVector R) :
    HilbertVector R :=
  NormalizedVector.invSqrt2 ^ width • vector

/-- The actual stored source read, with its original complete high/low word domain. -/
private def storedWordTable {Data : Type} {encoding : BinaryLabelEncoding Data}
    {ctx : RuntimeCtx .quantum} {wordWidth lowWidth highRemaining : Nat}
    (parameters : CycleParameters encoding ctx wordWidth lowWidth highRemaining)
    (store : Store ctx) : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ wordWidth) :=
  tableValue (wordWidth := wordWidth) (width := highRemaining + lowWidth)
    (store.read parameters.source)

/-- Only five actual table/storage invariants, tied to these parameters, store and modulus. -/
private structure CycleStorage {Data : Type} {encoding : BinaryLabelEncoding Data}
    {ctx : RuntimeCtx .quantum} {wordWidth lowWidth highRemaining : Nat}
    (parameters : CycleParameters encoding ctx wordWidth lowWidth highRemaining)
    (store : Store ctx) (modulus : Nat) : Prop where
  canonical : ∀ top address, (storedWordTable parameters store top address).val < modulus
  outputDistinct : Function.Injective fun index => (parameters.output index).key
  protection : RuntimeRow.Protection (.storage parameters.mask.toCStorageRef)
    parameters.parity parameters.temporary
    (fun row : Bool × Fin (2 ^ highRemaining) =>
      splitInputs parameters.source row.1 row.2)
  outputFree : ∀ index top row column,
    (parameters.output index).key ∉ (splitInputs parameters.source top row column).storageKeys
  maskFree : ∀ top row column,
    parameters.mask.key ∉ (splitInputs parameters.source top row column).storageKeys

end
end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section

/-- The two complete physical labels with the same arbitrary external Reference. -/
private def inputReferenceLabels {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (source : Query.Sparse.Inputs capacity ctx) (Reference : Register)
    (reference : Reference.Index) (initial final : Raw capacity) :
    (ctx.register.prod Reference).Index × (ctx.register.prod Reference).Index :=
  ((measuredEncodedBasis (Data := Raw capacity) (encoding := encoding capacity) (ctx := ctx)
      (QubitLayout.canonical (encoding capacity).width) source.sameWires initial, reference),
    (measuredEncodedBasis (Data := Raw capacity) (encoding := encoding capacity) (ctx := ctx)
      (QubitLayout.canonical (encoding capacity).width) source.sameWires final, reference))

/-- Four pure full-Raw calculation invariants of this exact table and query stage data. -/
private structure QueryNumbers (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (wordTable : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (occurrence : Fin 6) (initial : Raw capacity) : Prop where
  lookupClean : (selector capacity stream (highRemaining + lowWidth) bounded).CleanFrom 0 initial
  graph : (unlookup (Nat.le_refl capacity) stream .work1 highRemaining lowWidth bounded fits).Graph
    (splitTable wordTable)
    (queryStages params within stream highRemaining lowWidth bounded fits wordTable
      occurrence initial).2.1
  highClean : (selector capacity stream highRemaining
    ((Nat.le_add_right highRemaining lowWidth).trans bounded)).CleanFrom 0
    (queryStages params within stream highRemaining lowWidth bounded fits wordTable
      occurrence initial).2.1
  cleared : resultSetConstant (resultWord (Nat.le_refl capacity) .work1) 0
      (queryStages params within stream highRemaining lowWidth bounded fits wordTable
        occurrence initial).2.1 =
    (queryStages params within stream highRemaining lowWidth bounded fits wordTable
      occurrence initial).2.2

/-- The original bounded seed domain supplies all four pure invariants internally. -/
private lemma queryNumbers_seeded (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (wordTable : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top address, (wordTable top address).val < Arithmetic.Sparse.modulus params)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3) :
    let initial : Raw capacity :=
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity seedWithin
        input numerator flags, (address, 0))
    QueryNumbers params within stream highRemaining lowWidth bounded fits wordTable occurrence
      initial := by
  intro initial
  constructor
  · exact Query.seeded_lookupClean stream highRemaining lowWidth bounded
      (Arithmetic.Sparse.modulus params) seedWithin input numerator flags address
  · exact actual_seeded_body_graph params within stream highRemaining lowWidth bounded fits
      wordTable canonical seedWithin input numerator flags address inputBound numeratorBound
      occurrence ordinary
  · exact actual_seeded_body_high_clean params within stream highRemaining lowWidth bounded fits
      wordTable canonical seedWithin input numerator flags address inputBound numeratorBound
      occurrence ordinary
  · exact actual_seeded_body_clear params within stream highRemaining lowWidth bounded fits
      wordTable canonical seedWithin input numerator flags address inputBound numeratorBound
      occurrence ordinary

/-- Quantum action on the actual stored query, with only pure calculation invariants supplied. -/
private lemma input_raw_query_basis (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Query.Sparse.Inputs capacity ctx)
    (occurrence : Fin 6) (store : Store ctx)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) (reference : Reference.Index)
    (path : source.Outcome (services := services) occurrence) (initial : Raw capacity) :
    let parameters : RuntimeTable.CycleParameters (Data := Raw capacity)
        (encoding capacity) ctx capacity source.lowWidth source.highRemaining :=
      source.parameters occurrence
    let wordTable : Bool → Fin (2 ^ (source.highRemaining + source.lowWidth)) →
        Fin (2 ^ capacity) := RuntimeTable.storedWordTable parameters store
    let stages : Raw capacity × Raw capacity × Raw capacity :=
      queryStages params within source.stream source.highRemaining source.lowWidth source.bounded
        source.fits wordTable occurrence initial
    let labels : (ctx.register.prod Reference).Index × (ctx.register.prod Reference).Index :=
      inputReferenceLabels source Reference reference initial stages.2.2
    RuntimeTable.CycleStorage parameters store (Arithmetic.Sparse.modulus params) →
    QueryNumbers params within source.stream source.highRemaining source.lowWidth source.bounded
      source.fits wordTable occurrence initial →
    HilbertOperator.BasisAction (R := ctx.register.prod Reference) (Index := Unit)
      (source.operator params within (services := services) occurrence
        environment Reference store path)
      ((NormalizedVector.invSqrt2 : ℂ) ^ capacity)
      (fun _ => labels.1) (fun _ => labels.2) := by
  intro parameters wordTable stages labels storage numbers index
  refine (parameters.insertedBranchOperator_basisAction (services := services)
    (source.body params within occurrence) storage.outputDistinct storage.protection
    storage.outputFree storage.maskFree environment.quantum store initial path
    (Reference := Reference) (Index := Unit) (fun _ => initial) (fun _ => stages.2.1)
    ?_ ?_ ?_ ?_ (fun _ => reference) index).trans ?_
  · intro _
    exact numbers.lookupClean
  · intro _
    exact UnitaryCircuit.Realizes.equalWires_apply_encoded_ket (Data := Raw capacity)
      (encoding := encoding capacity) (physical := QubitLayout.canonical (encoding capacity).width)
      ctx.quantumLayout source.sameWires
      (Query.Sparse.body_realizes params within source.stream
        (source.highRemaining + source.lowWidth) source.bounded occurrence environment.quantum)
      stages.1
  · intro _
    exact RuntimeTable.splitInputs_graph parameters.frame parameters.source store stages.2.1
      numbers.graph
  · intro _
    exact numbers.highClean
  · exact congrArg (fun state : Raw capacity =>
      RuntimeTable.paidScaledVector (R := ctx.register.prod Reference) capacity
        (encodedReferenceVector (Data := Raw capacity) (encoding := encoding capacity) (ctx := ctx)
          (QubitLayout.canonical (encoding capacity).width) source.sameWires state
          (Reference := Reference) reference)) numbers.cleared

/-- The actual complete seeded query column on its real allocated input record. -/
lemma input_seeded_query_column (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Query.Sparse.Inputs capacity ctx)
    (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3) (store : Store ctx)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) (reference : Reference.Index)
    (path : source.Outcome (services := services) occurrence)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params) :
    let parameters : RuntimeTable.CycleParameters (Data := Raw capacity)
        (encoding capacity) ctx capacity
        source.lowWidth source.highRemaining := source.parameters occurrence
    let wordTable : Bool → Fin (2 ^ (source.highRemaining + source.lowWidth)) →
        Fin (2 ^ capacity) := RuntimeTable.storedWordTable parameters store
    RuntimeTable.CycleStorage parameters store (Arithmetic.Sparse.modulus params) →
    let initial : Raw capacity :=
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity seedWithin
        input numerator flags, (address, 0))
    let stages : Raw capacity × Raw capacity × Raw capacity :=
      queryStages params within source.stream source.highRemaining source.lowWidth source.bounded
        source.fits wordTable occurrence initial
    let labels : (ctx.register.prod Reference).Index × (ctx.register.prod Reference).Index :=
      inputReferenceLabels source Reference reference initial stages.2.2
    HilbertOperator.BasisAction (R := ctx.register.prod Reference) (Index := Unit)
      (source.operator params within (services := services) occurrence
        environment Reference store path)
      ((NormalizedVector.invSqrt2 : ℂ) ^ capacity)
      (fun _ => labels.1) (fun _ => labels.2) := by
  intro parameters wordTable storage initial stages labels
  exact input_raw_query_basis (services := services) params within source occurrence store
    environment Reference reference
    path initial storage
    (queryNumbers_seeded params within source.stream source.highRemaining source.lowWidth
      source.bounded source.fits wordTable storage.canonical seedWithin input numerator flags
      address inputBound numeratorBound occurrence ordinary)

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
