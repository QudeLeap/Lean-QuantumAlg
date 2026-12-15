/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch
import all
  QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch.Repetition
import all QuantumAlg.Core.Execution.Basis.Seeded
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases.Unitary
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Reload
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Born
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Placement

/-! # The selected actual Ekerå–Håstad member acts at the original source amplitudes -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
namespace Repetition

open Execution ShortDLP.CompiledMAU
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {ctx : RuntimeCtx .quantum} (N : Nat) (wires : BankWires N ctx)

private abbrev start : ctx.register.Index :=
  (RuntimePlacement.basisEquiv (shortLogBits N) (tradeoffBits N) (arithmeticBits N) wires).symm
    (ShortDLP.CompiledMAU.reloadLabel (shortLogBits N) (tradeoffBits N) (arithmeticBits N) N)

private abbrev generator (raw : (ParameterShape N).Value) := parameterUnit raw

private abbrev target (raw : (ParameterShape N).Value) := parameterTarget raw

private def sourceAmplitude (raw : (ParameterShape N).Value) (row : ctx.register.Index) : ℂ :=
  (ShortDLP.CompiledMAU.evolvedState (shortLogBits N) (tradeoffBits N) (arithmeticBits N) N
    (generator N raw) (target N raw)).normalized
    (RuntimePlacement.basisEquiv (shortLogBits N) (tradeoffBits N) (arithmeticBits N) wires row)

private def literalMember (word : Fin (2 ^ modulusBits N)) :=
  let raw := ProductDispatch.withFirst N word
  RuntimePlacement.memberProgram (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
    wires N (generator N raw) (target N raw)

private lemma originalColumn (raw : (ParameterShape N).Value)
    (environment : RuntimeRound.Fixed.model.Environment) (row : ctx.register.Index) :
    ((literalMember N wires (Circuit.ProductTag.wordIndex raw.first)).matrix
      environment.quantum) row (start N wires) = sourceAmplitude N wires raw row := by
  let m := shortLogBits N
  let ell := tradeoffBits N
  let width := arithmeticBits N
  let member := RuntimePlacement.memberProgram m ell width wires N (generator N raw) (target N raw)
  have chosen : literalMember N wires (Circuit.ProductTag.wordIndex raw.first) = member :=
    congrArg₂ (RuntimePlacement.memberProgram m ell width wires N)
      (ProductDispatch.originalCoefficients N raw).1 (ProductDispatch.originalCoefficients N raw).2
  rw [chosen]
  let initial := NormalizedVector.ket (R := ctx.register) (start N wires)
  have source : (member.applyNormalized environment.quantum initial) row =
      sourceAmplitude N wires raw row :=
    RuntimePlacement.shortDLP_runtimeMember_seed_amplitude (environment := environment.quantum)
      m ell width wires N (generator N raw) (target N raw) row
  have column :
      ((member.matrix environment.quantum : HilbertOperator ctx.register)) row (start N wires) =
        (member.applyNormalized environment.quantum initial) row := by
    change _ = HilbertOperator.applyVec (member.matrix environment.quantum) initial row
    exact (HilbertOperator.applyVec_ket (member.matrix environment.quantum)
      (start N wires) row).symm
  exact column.trans source

/-- Each complete actual Store retains its own source amplitude and both reference coordinates. -/
lemma selected_source_store_entry (parameter : Parameter N ctx)
    (environment : RuntimeRound.Fixed.model.Environment) {Reference : Register}
    {History : Type} [Fintype History]
    (state : State ctx Reference (RuntimeRound.Fixed.model.HiddenState × History))
    (seeded : BasisSeeded.Holds (start N wires) state) (original : Store ctx)
    (left right : ctx.register.Index) (leftRef rightRef : Reference.Index) :
    (((Circuit.ProductFieldCases.code parameter (arm N wires)).execute
      environment Reference state).filterClassical
      (fun entry => entry.1 = original)).quantumMarginal.matrix (left, leftRef) (right, rightRef) =
      sourceAmplitude N wires (original.read parameter) left *
        (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal.matrix
          (start N wires, leftRef) (start N wires, rightRef) *
        star (sourceAmplitude N wires (original.read parameter) right) := by
  let program := literalMember N wires
    (Circuit.ProductTag.wordIndex (original.read parameter).first)
  let coefficient :=
    (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal.matrix
      (start N wires, leftRef) (start N wires, rightRef)
  have selection := Circuit.ProductFieldCases.unitary_store (allowAllocation := true)
    parameter (literalMember N wires) environment Reference state original
    (left, leftRef) (right, rightRef)
  have seedColumn := BasisSeeded.unitary_entry (start N wires) state seeded
    (program.matrix environment.quantum) original left right leftRef rightRef
  exact selection.trans (seedColumn.trans (congrArg₂
    (fun a b : ℂ => a * coefficient * star b)
    (originalColumn N wires (original.read parameter) environment left)
    (originalColumn N wires (original.read parameter) environment right)))

private lemma norm_weight (amplitude coefficient : ℂ) :
    amplitude * coefficient * star amplitude = ((‖amplitude‖ ^ 2 : ℝ) : ℂ) * coefficient := by
  calc
    _ = (amplitude * star amplitude) * coefficient := by ring
    _ = _ := congrArg (fun value : ℂ => value * coefficient)
      (by simpa only [Complex.star_def, Complex.ofReal_pow] using Complex.mul_conj' amplitude)

/-- The original Born weights act on the exact selected raw Store/reference fibers. -/
lemma selected_source_fiber (parameter : Parameter N ctx)
    (environment : RuntimeRound.Fixed.model.Environment) {Reference : Register}
    {History : Type} [Fintype History]
    (state : State ctx Reference (RuntimeRound.Fixed.model.HiddenState × History))
    (seeded : BasisSeeded.Holds (start N wires) state)
    (weight : Store ctx → ctx.register.Index → ℂ) (leftRef rightRef : Reference.Index) :
    let selected := Circuit.ProductFieldCases.code parameter (arm N wires)
    ExecutionState.referenceFiberSum (selected.execute environment Reference state)
      (fun entry basis => weight entry.1 basis) leftRef rightRef =
      ∑ basis : ctx.register.Index, ∑ original : Store ctx, weight original basis *
        (((‖sourceAmplitude N wires (original.read parameter) basis‖ ^ 2 : ℝ) : ℂ) *
          (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal.matrix
            (start N wires, leftRef) (start N wires, rightRef)) := by
  intro selected
  refine (BasisSeeded.fiber_store_blocks
    (selected.execute environment Reference state) weight leftRef rightRef).trans ?_
  apply Finset.sum_congr rfl
  intro basis _
  apply Finset.sum_congr rfl
  intro original _
  apply congrArg (fun value : ℂ => weight original basis * value)
  exact (selected_source_store_entry N wires parameter environment state seeded
    original basis basis leftRef rightRef).trans (norm_weight _ _)

end

end Repetition
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
