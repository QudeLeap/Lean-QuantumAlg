/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Arithmetic
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope.Execution

/-! # Composition and transport of scaled canonical source columns -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

noncomputable section

open Execution Execution.Instrument
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Multiplication.Gidney.Measured
open MAU.Addition.Gidney.Measured.Instruction
open scoped BigOperators

private lemma compose_scaled_stage (ctx : RuntimeCtx .quantum) (width N : Nat)
    (wires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (positive : 0 < N) (fitted : N ≤ 2 ^ width) (unit : (ZMod N)ˣ) (index : Nat)
    (head tail : HilbertOperator ctx.register) (headScalar tailScalar : ℂ)
    (coefficient : Fin 2 → ℂ) (kernel : Matrix (Fin N) (Fin N) ℂ)
    (Reference : Register) (source : Fin N) (reference : Reference.Index)
    (first : (referenceLift Reference head).applyVec
      (EncodedPower.wordKet ctx width wires Reference 0
        (Stream.canonicalWord width N fitted source) reference) =
      headScalar • Stream.stageCanonicalVector ctx width wires N positive fitted unit index
        Reference source reference coefficient)
    (last : ∀ input : Fin N, (referenceLift Reference tail).applyVec
      (EncodedPower.wordKet ctx width wires Reference 0
        (Stream.canonicalWord width N fitted input) reference) =
      tailScalar • Stream.sourceExpansion ctx width wires N fitted Reference
        (fun target => kernel target input) reference) :
    (referenceLift Reference (tail * head)).applyVec
        (EncodedPower.wordKet ctx width wires Reference 0
          (Stream.canonicalWord width N fitted source) reference) =
      (headScalar * tailScalar) • Stream.sourceExpansion ctx width wires N fitted Reference
        (fun target => ∑ bit : Fin 2, coefficient bit *
          kernel target (Stream.movedSource N positive unit index bit source)) reference := by
  rw [referenceLift_mul, HilbertOperator.mul_applyVec, first, HilbertOperator.applyVec_smul]
  unfold Stream.stageCanonicalVector
  simp only [HilbertOperator.applyVec_sum, HilbertOperator.applyVec_smul, last]
  let moved := fun bit => Stream.movedSource N positive unit index bit source
  let column := fun bit => Stream.sourceExpansion ctx width wires N fitted Reference
    (fun target => kernel target (moved bit)) reference
  have regroup :
      (∑ bit : Fin 2, coefficient bit • (tailScalar • column bit)) =
        tailScalar • (∑ bit : Fin 2, coefficient bit • column bit) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro bit _
    rw [smul_smul, smul_smul, mul_comm (coefficient bit) tailScalar]
  rw [regroup, smul_smul]
  exact congrArg (fun vector => (headScalar * tailScalar) • vector)
    (Stream.expansion_compose (fun target =>
      EncodedPower.wordKet ctx width wires Reference 0
        (Stream.canonicalWord width N fitted target) reference) coefficient kernel moved)

private def SourceColumn {ctx : RuntimeCtx .quantum} (capacity N : Nat)
    (fitted : N ≤ 2 ^ capacity)
    (wires : (Physical.qubits capacity).toQuantum.wires = ctx.quantumLayout.wires)
    (Reference : Register) (source : Fin N) (reference : Reference.Index)
    (operator : HilbertOperator ctx.register) (amplitude : ℂ)
    (kernel : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (referenceLift Reference operator).applyVec
      (EncodedPower.wordKet ctx capacity wires Reference 0
        (Stream.canonicalWord capacity N fitted source) reference) =
    amplitude • Stream.sourceExpansion ctx capacity wires N fitted Reference
      (fun target => kernel target source) reference

private lemma transfer_source_column {ctx : RuntimeCtx .quantum} (capacity N : Nat)
    (fitted : N ≤ 2 ^ capacity)
    (wires : (Physical.qubits capacity).toQuantum.wires = ctx.quantumLayout.wires)
    (Reference : Register) (source : Fin N) (reference : Reference.Index)
    {actual composed : HilbertOperator ctx.register} {weight product : ℂ}
    {kernel expanded : Matrix (Fin N) (Fin N) ℂ}
    (sameOperator : actual = composed) (sameWeight : weight = product)
    (sameKernel : kernel = expanded)
    (proof : SourceColumn capacity N fitted wires Reference source reference
      composed product expanded) :
    SourceColumn capacity N fitted wires Reference source reference actual weight kernel := by
  rw [sameOperator, sameWeight, sameKernel]
  exact proof

private def packedColumnOperator {ctx : RuntimeCtx .quantum} {code : Circuit model ctx ctx}
    {environment : model.Environment} (actual : RecordedInstrument.Packed code environment)
    (before : Store ctx × model.HiddenState) (outcome : actual.1) :
    HilbertOperator ctx.register :=
  letI : Fintype actual.1 := actual.2.1
  actual.2.2.operator before outcome

private def ActualColumnLaw {ctx : RuntimeCtx .quantum} {code : Circuit model ctx ctx}
    {environment : model.Environment} (actual : RecordedInstrument.Packed code environment)
    (capacity N : Nat) (fitted : N ≤ 2 ^ capacity)
    (wires : (Physical.qubits capacity).toQuantum.wires = ctx.quantumLayout.wires)
    (admitted : Store ctx × model.HiddenState → Prop)
    (amplitude : (Store ctx × model.HiddenState) → actual.1 → ℂ)
    (kernel : Store ctx → actual.1 → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  let : Fintype actual.1 := actual.2.1
  ∀ before outcome, admitted before →
    ∀ (Reference : Register) (source : Fin N) (reference : Reference.Index),
      SourceColumn capacity N fitted wires Reference source reference
        (packedColumnOperator actual before outcome) (amplitude before outcome)
        (kernel before.1 outcome)

private lemma actual_column_at {ctx : RuntimeCtx .quantum} {code : Circuit model ctx ctx}
    {environment : model.Environment} {actual : RecordedInstrument.Packed code environment}
    {capacity N : Nat} {fitted : N ≤ 2 ^ capacity}
    {wires : (Physical.qubits capacity).toQuantum.wires = ctx.quantumLayout.wires}
    {admitted : Store ctx × model.HiddenState → Prop}
    {amplitude : (Store ctx × model.HiddenState) → actual.1 → ℂ}
    {kernel : Store ctx → actual.1 → Matrix (Fin N) (Fin N) ℂ}
    (law : ActualColumnLaw actual capacity N fitted wires admitted amplitude kernel)
    (before : Store ctx × model.HiddenState) (outcome : actual.1) (legal : admitted before)
    (Reference : Register) (source : Fin N) (reference : Reference.Index) :
    SourceColumn capacity N fitted wires Reference source reference
      (packedColumnOperator actual before outcome) (amplitude before outcome)
      (kernel before.1 outcome) :=
  law before outcome legal Reference source reference

private lemma identity_source_column (ctx : RuntimeCtx .quantum) (capacity N : Nat)
    (wires : (Physical.qubits capacity).toQuantum.wires = ctx.quantumLayout.wires)
    (fitted : N ≤ 2 ^ capacity) (Reference : Register) (source : Fin N)
    (reference : Reference.Index) :
    (referenceLift Reference (1 : HilbertOperator ctx.register)).applyVec
      (EncodedPower.wordKet ctx capacity wires Reference 0
        (Stream.canonicalWord capacity N fitted source) reference) =
      Stream.sourceExpansion ctx capacity wires N fitted Reference
        (fun target => (1 : Matrix (Fin N) (Fin N) ℂ) target source) reference := by
  rw [MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope.lift_one,
    HilbertOperator.one_applyVec]
  exact (Stream.sourceExpansion_identity ctx capacity N wires fitted
    Reference source reference).symm

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
