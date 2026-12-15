/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Finish.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Target
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.WordUpdate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded

/-! # The actual final two stored query operators at their internally calculated full Raw labels -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Finish
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

private lemma last_query4 (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Query.Sparse.Inputs capacity ctx)
    (store : Store ctx)
    (data : WordInputs params capacity)
    (storage : RuntimeTable.CycleStorage (source.parameters (4 : Fin 6)) store
      (Arithmetic.Sparse.modulus params)) :
    let initial : Raw capacity := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      data.seedWithin
      data.input data.numerator data.flags data.address
    Control.digitEnabled capacity source.stream
      (source.highRemaining + source.lowWidth) source.bounded initial = true →
    (queryStages params within source.stream source.highRemaining source.lowWidth
      source.bounded source.fits (RuntimeTable.storedWordTable (source.parameters (4 : Fin 6))
        store) (4 : Fin 6) initial).2.2 =
          (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
              (modularSumWord params within
          (Query.selectedWord source.stream source.highRemaining source.lowWidth source.bounded
            (RuntimeTable.storedWordTable (source.parameters (4 : Fin 6)) store) initial)
              data.input)
          data.numerator data.flags data.address) := by
  intro initial selected
  have numeric := seeded_query_target_numeric params within source.stream source.highRemaining
    source.lowWidth source.bounded source.fits
    (RuntimeTable.storedWordTable (source.parameters (4 : Fin 6)) store) storage.canonical
    data.seedWithin data.input data.numerator data.flags data.address data.inputBound
      data.numeratorBound
      (4 : Fin 6) (by decide) selected
  exact seeded_modular_work2_update params within data _ _ numeric

/-- The actual q4 active column, retaining all original input and paid-path domains. -/
lemma input_query4_active (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Query.Sparse.Inputs capacity ctx)
    (store : Store ctx)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) (reference : Reference.Index)
    (path : source.Outcome (services := services) (4 : Fin 6))
    (data : WordInputs params capacity)
    (storage : RuntimeTable.CycleStorage (source.parameters (4 : Fin 6)) store
      (Arithmetic.Sparse.modulus params)) :
    let initial : Raw capacity := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      data.seedWithin
      data.input data.numerator data.flags data.address
    Control.digitEnabled capacity source.stream
      (source.highRemaining + source.lowWidth) source.bounded initial = true →
    HilbertOperator.applyVec
      (source.operator params within (4 : Fin 6) environment Reference store path)
      (encodedReferenceVector (Data := Raw capacity) (encoding := encoding capacity)
        (ctx := ctx) (QubitLayout.canonical _) source.sameWires initial
        (Reference := Reference) reference) =
      RuntimeTable.paidScaledVector capacity (
        encodedReferenceVector (Data := Raw capacity) (encoding := encoding capacity)
          (ctx := ctx) (QubitLayout.canonical _) source.sameWires
          (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
              (modularSumWord params within
          (Query.selectedWord source.stream source.highRemaining source.lowWidth source.bounded
            (RuntimeTable.storedWordTable (source.parameters (4 : Fin 6)) store) initial)
              data.input)
          data.numerator data.flags data.address) (Reference := Reference) reference) := by
  intro initial selected
  exact input_seeded_target_column params within source (4 : Fin 6) (by decide) store
    environment Reference reference path data.seedWithin data.input data.numerator data.flags
      data.address
      data.inputBound data.numeratorBound storage _
      (last_query4 params within source store data storage selected)


/-- The actual q4 inactive column, retaining all original input and paid-path domains. -/
lemma input_query4_inactive (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Query.Sparse.Inputs capacity ctx)
    (store : Store ctx)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) (reference : Reference.Index)
    (path : source.Outcome (services := services) (4 : Fin 6))
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    (storage : RuntimeTable.CycleStorage (source.parameters (4 : Fin 6)) store
      (Arithmetic.Sparse.modulus params)) :
    let initial : Raw capacity := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      seedWithin
      input numerator flags address
    Control.digitEnabled capacity source.stream
      (source.highRemaining + source.lowWidth) source.bounded initial = false →
    HilbertOperator.applyVec
      (source.operator params within (4 : Fin 6) environment Reference store path)
      (encodedReferenceVector (Data := Raw capacity) (encoding := encoding capacity)
        (ctx := ctx) (QubitLayout.canonical _) source.sameWires initial
        (Reference := Reference) reference) =
      RuntimeTable.paidScaledVector capacity (
        encodedReferenceVector (Data := Raw capacity) (encoding := encoding capacity)
          (ctx := ctx) (QubitLayout.canonical _) source.sameWires
          initial (Reference := Reference) reference) := by
  intro initial selected
  apply input_seeded_target_column params within source (4 : Fin 6) (by decide) store
    environment Reference reference path seedWithin input numerator flags address
      inputBound numeratorBound storage _
  exact original_seeded_inactive_body_target params within source.stream source.highRemaining
    source.lowWidth source.bounded source.fits
    (RuntimeTable.storedWordTable (source.parameters (4 : Fin 6)) store) seedWithin
      input numerator flags address (4 : Fin 6) (by decide) selected

/-- The complete actual q4 column, with both real data cases supplied internally. -/
lemma input_query4_column (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Query.Sparse.Inputs capacity ctx)
    (store : Store ctx)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) (reference : Reference.Index)
    (path : source.Outcome (services := services) (4 : Fin 6))
    (data : WordInputs params capacity)
    (storage : RuntimeTable.CycleStorage (source.parameters (4 : Fin 6)) store
      (Arithmetic.Sparse.modulus params)) :
    let initial : Raw capacity := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      data.seedWithin
      data.input data.numerator data.flags data.address
    HilbertOperator.applyVec
      (source.operator params within (4 : Fin 6) environment Reference store path)
      (encodedReferenceVector (Data := Raw capacity) (encoding := encoding capacity)
        (ctx := ctx) (QubitLayout.canonical _) source.sameWires initial
        (Reference := Reference) reference) =
      RuntimeTable.paidScaledVector capacity (
        encodedReferenceVector (Data := Raw capacity) (encoding := encoding capacity)
          (ctx := ctx) (QubitLayout.canonical _) source.sameWires
          (if Control.digitEnabled capacity source.stream
              (source.highRemaining + source.lowWidth) source.bounded initial then
            seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
              (modularSumWord params within
          (Query.selectedWord source.stream source.highRemaining source.lowWidth source.bounded
            (RuntimeTable.storedWordTable (source.parameters (4 : Fin 6)) store) initial)
              data.input)
          data.numerator data.flags data.address
           else initial) (Reference := Reference) reference) := by
  intro initial
  have activeColumn := input_query4_active params within source store environment Reference
    reference path data storage
  have inactiveColumn := input_query4_inactive params within source store environment Reference
    reference path data.seedWithin data.input data.numerator data.flags data.address
      data.inputBound data.numeratorBound storage
  split_ifs with selected
  · exact activeColumn selected
  · exact inactiveColumn (Bool.eq_false_of_not_eq_true selected)


private lemma last_query5 (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Query.Sparse.Inputs capacity ctx)
    (store : Store ctx)
    (data : WordInputs params capacity)
    (storage : RuntimeTable.CycleStorage (source.parameters (5 : Fin 6)) store
      (Arithmetic.Sparse.modulus params)) :
    let initial : Raw capacity := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      data.seedWithin
      data.input data.numerator data.flags data.address
    Control.digitEnabled capacity source.stream
      (source.highRemaining + source.lowWidth) source.bounded initial = true →
    (queryStages params within source.stream source.highRemaining source.lowWidth
      source.bounded source.fits (RuntimeTable.storedWordTable (source.parameters (5 : Fin 6))
        store) (5 : Fin 6) initial).2.2 =
          (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
              data.input
          (modularSumWord params within
            (Query.selectedWord source.stream source.highRemaining source.lowWidth source.bounded
              (RuntimeTable.storedWordTable (source.parameters (5 : Fin 6)) store) initial)
      data.numerator) data.flags data.address) := by
  intro initial selected
  have numeric := seeded_query_target_numeric params within source.stream source.highRemaining
    source.lowWidth source.bounded source.fits
    (RuntimeTable.storedWordTable (source.parameters (5 : Fin 6)) store) storage.canonical
    data.seedWithin data.input data.numerator data.flags data.address data.inputBound
      data.numeratorBound
      (5 : Fin 6) (by decide) selected
  exact seeded_modular_numerator_update params within data _ _ numeric

/-- The actual q5 active column, retaining all original input and paid-path domains. -/
lemma input_query5_active (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Query.Sparse.Inputs capacity ctx)
    (store : Store ctx)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) (reference : Reference.Index)
    (path : source.Outcome (services := services) (5 : Fin 6))
    (data : WordInputs params capacity)
    (storage : RuntimeTable.CycleStorage (source.parameters (5 : Fin 6)) store
      (Arithmetic.Sparse.modulus params)) :
    let initial : Raw capacity := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      data.seedWithin
      data.input data.numerator data.flags data.address
    Control.digitEnabled capacity source.stream
      (source.highRemaining + source.lowWidth) source.bounded initial = true →
    HilbertOperator.applyVec
      (source.operator params within (5 : Fin 6) environment Reference store path)
      (encodedReferenceVector (Data := Raw capacity) (encoding := encoding capacity)
        (ctx := ctx) (QubitLayout.canonical _) source.sameWires initial
        (Reference := Reference) reference) =
      RuntimeTable.paidScaledVector capacity (
        encodedReferenceVector (Data := Raw capacity) (encoding := encoding capacity)
          (ctx := ctx) (QubitLayout.canonical _) source.sameWires
          (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
              data.input
          (modularSumWord params within
            (Query.selectedWord source.stream source.highRemaining source.lowWidth source.bounded
              (RuntimeTable.storedWordTable (source.parameters (5 : Fin 6)) store) initial)
      data.numerator) data.flags data.address) (Reference := Reference) reference) := by
  intro initial selected
  exact input_seeded_target_column params within source (5 : Fin 6) (by decide) store
    environment Reference reference path data.seedWithin data.input data.numerator data.flags
      data.address
      data.inputBound data.numeratorBound storage _
      (last_query5 params within source store data storage selected)


/-- The actual q5 inactive column, retaining all original input and paid-path domains. -/
lemma input_query5_inactive (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Query.Sparse.Inputs capacity ctx)
    (store : Store ctx)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) (reference : Reference.Index)
    (path : source.Outcome (services := services) (5 : Fin 6))
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    (storage : RuntimeTable.CycleStorage (source.parameters (5 : Fin 6)) store
      (Arithmetic.Sparse.modulus params)) :
    let initial : Raw capacity := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      seedWithin
      input numerator flags address
    Control.digitEnabled capacity source.stream
      (source.highRemaining + source.lowWidth) source.bounded initial = false →
    HilbertOperator.applyVec
      (source.operator params within (5 : Fin 6) environment Reference store path)
      (encodedReferenceVector (Data := Raw capacity) (encoding := encoding capacity)
        (ctx := ctx) (QubitLayout.canonical _) source.sameWires initial
        (Reference := Reference) reference) =
      RuntimeTable.paidScaledVector capacity (
        encodedReferenceVector (Data := Raw capacity) (encoding := encoding capacity)
          (ctx := ctx) (QubitLayout.canonical _) source.sameWires
          initial (Reference := Reference) reference) := by
  intro initial selected
  apply input_seeded_target_column params within source (5 : Fin 6) (by decide) store
    environment Reference reference path seedWithin input numerator flags address
      inputBound numeratorBound storage _
  exact original_seeded_inactive_body_target params within source.stream source.highRemaining
    source.lowWidth source.bounded source.fits
    (RuntimeTable.storedWordTable (source.parameters (5 : Fin 6)) store) seedWithin
      input numerator flags address (5 : Fin 6) (by decide) selected

/-- The complete actual q5 column, with both real data cases supplied internally. -/
lemma input_query5_column (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Query.Sparse.Inputs capacity ctx)
    (store : Store ctx)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) (reference : Reference.Index)
    (path : source.Outcome (services := services) (5 : Fin 6))
    (data : WordInputs params capacity)
    (storage : RuntimeTable.CycleStorage (source.parameters (5 : Fin 6)) store
      (Arithmetic.Sparse.modulus params)) :
    let initial : Raw capacity := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      data.seedWithin
      data.input data.numerator data.flags data.address
    HilbertOperator.applyVec
      (source.operator params within (5 : Fin 6) environment Reference store path)
      (encodedReferenceVector (Data := Raw capacity) (encoding := encoding capacity)
        (ctx := ctx) (QubitLayout.canonical _) source.sameWires initial
        (Reference := Reference) reference) =
      RuntimeTable.paidScaledVector capacity (
        encodedReferenceVector (Data := Raw capacity) (encoding := encoding capacity)
          (ctx := ctx) (QubitLayout.canonical _) source.sameWires
          (if Control.digitEnabled capacity source.stream
              (source.highRemaining + source.lowWidth) source.bounded initial then
            seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
              data.input
          (modularSumWord params within
            (Query.selectedWord source.stream source.highRemaining source.lowWidth source.bounded
              (RuntimeTable.storedWordTable (source.parameters (5 : Fin 6)) store) initial)
      data.numerator) data.flags data.address
           else initial) (Reference := Reference) reference) := by
  intro initial
  have activeColumn := input_query5_active params within source store environment Reference
    reference path data storage
  have inactiveColumn := input_query5_inactive params within source store environment Reference
    reference path data.seedWithin data.input data.numerator data.flags data.address
      data.inputBound data.numeratorBound storage
  split_ifs with selected
  · exact activeColumn selected
  · exact inactiveColumn (Bool.eq_false_of_not_eq_true selected)


end
end Query.Sparse.Finish
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
