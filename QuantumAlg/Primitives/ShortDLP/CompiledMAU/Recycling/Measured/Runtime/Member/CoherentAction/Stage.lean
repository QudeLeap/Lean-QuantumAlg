/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.TaggedKernel

/-! # Feedback, chronological writes and the normalized one-stage action -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

noncomputable section

open Execution Execution.Instrument
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Multiplication.Gidney.Measured
open MAU.Addition.Gidney.Measured.Instruction
open QuantumFourierTransform.Semiclassical (Bits)
open scoped BigOperators

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

private abbrev KernelCtx := context caller noQuantum m ell (width + 1)

private abbrev OutputCell {bits : Nat} (selection : Fin bits → Fin (resultBits m ell))
    (index : Fin bits) :=
  resultCell caller noQuantum m ell (width + 1) (selection index)

private def writeMeasured {bits : Nat} (selection : Fin bits → Fin (resultBits m ell))
    (index : Fin bits) (store : Store (KernelCtx caller noQuantum m ell width))
    (value : Fin 2) : Store (KernelCtx caller noQuantum m ell width) :=
  store.write (OutputCell caller noQuantum m ell width selection index) (.finite value)

private def coefficientAt {bits : Nat} (selection : Fin bits → Fin (resultBits m ell))
    (index : Fin bits) (store : Store (KernelCtx caller noQuantum m ell width)) (tag : Fin 2) :
    Fin 2 → ℂ :=
  Stream.stageCoefficient 1 (feedbackScalar caller noQuantum m ell (width + 1) true
    (OutputCell caller noQuantum m ell width selection) index index.val le_rfl store) tag

private abbrev SuffixKernel (N bits : Nat) :=
  (remaining position : Nat) → position + remaining ≤ bits →
    Store (KernelCtx caller noQuantum m ell width) → Bits remaining →
    Matrix (Fin N) (Fin N) ℂ

private lemma suffix_current_lt {position remaining bits : Nat}
    (bounded : position + (remaining + 1) ≤ bits) : position < bits := by omega

private lemma suffix_tail_fit {position remaining bits : Nat}
    (bounded : position + (remaining + 1) ≤ bits) : position + 1 + remaining ≤ bits := by omega

private lemma tagged_kernel_step {bits : Nat} (selection : Fin bits → Fin (resultBits m ell))
    (N : Nat) (positive : 0 < N) (unit : (ZMod N)ˣ) (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (store : Store (KernelCtx caller noQuantum m ell width))
    (measured : Fin 2) (readout : Bits remaining) :
    let current : Fin bits := ⟨position, suffix_current_lt bounded⟩
    let kernel := taggedSuffixKernel caller noQuantum m ell (width + 1) selection N positive unit
    kernel (remaining + 1) position bounded store (measured, readout) =
      fun target source => ∑ bit : Fin 2,
        coefficientAt caller noQuantum m ell width selection current store measured bit *
          kernel remaining (position + 1) (suffix_tail_fit bounded)
            (store.write (OutputCell caller noQuantum m ell width selection current)
              (.finite measured)) readout target
            (Stream.movedSource N positive unit current.rev.val bit source) := rfl

private def LeadingColumn {ctx : RuntimeCtx .quantum} (capacity N : Nat)
    (wires : (Physical.qubits capacity).toQuantum.wires = ctx.quantumLayout.wires)
    (positive : 0 < N) (fitted : N ≤ 2 ^ capacity) (unit : (ZMod N)ˣ)
    (power : Nat) (Reference : Register) (source : Fin N) (reference : Reference.Index)
    (operator : HilbertOperator ctx.register) (amplitude : ℂ)
    (coefficient : Fin 2 → ℂ) : Prop :=
  (referenceLift Reference operator).applyVec
    (EncodedPower.wordKet ctx capacity wires Reference 0
      (Stream.canonicalWord capacity N fitted source) reference) =
    amplitude • Stream.stageCanonicalVector ctx capacity wires N positive fitted unit power
      Reference source reference coefficient

private def NormalizedStageLaw {ctx : RuntimeCtx .quantum}
    {bits : Nat} {code : Circuit model ctx ctx} {environment : model.Environment}
    (actual : RecordedInstrument.Packed code environment)
    (index : Fin bits) (selection : Fin bits → Fin (resultBits m ell))
    (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1)) (unit : (ZMod N)ˣ)
    (wires : (Physical.qubits (width + 1)).toQuantum.wires = ctx.quantumLayout.wires)
    (project : Store ctx → Store (KernelCtx caller noQuantum m ell width))
    (admitted : Store ctx × model.HiddenState → Prop)
    (tag : actual.1 → Fin 2) (amplitude : (Store ctx × model.HiddenState) → actual.1 → ℂ) :
    Prop :=
  let : Fintype actual.1 := actual.2.1
  ∀ before outcome, admitted before →
    ∀ (Reference : Register) (source : Fin N) (reference : Reference.Index),
      LeadingColumn (ctx := ctx) (width + 1) N wires positive fitted unit index.rev.val
        Reference source reference (actual.2.2.operator before outcome)
        (amplitude before outcome)
        (coefficientAt caller noQuantum m ell width selection index
          (project before.1) (tag outcome))

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
