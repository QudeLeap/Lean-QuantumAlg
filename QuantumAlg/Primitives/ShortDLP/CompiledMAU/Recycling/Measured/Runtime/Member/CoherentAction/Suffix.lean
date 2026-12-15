/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.CoherentAction.Columns
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.CoherentAction.Stage
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.ChronologicalReadout

/-! # Induction over the actual chronological outcomes, stores and hidden states -/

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

private lemma suffix_operator_step {ctx : RuntimeCtx .quantum} {bits : Nat}
    (code : Fin bits → Circuit model ctx ctx) (environment : model.Environment)
    (instrument : ∀ index, RecordedInstrument.Packed (code index) environment)
    (remaining position : Nat) (bounded : position + (remaining + 1) ≤ bits)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) :
    let actual := Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded
    let current : Fin bits := ⟨position, suffix_current_lt bounded⟩
    let head := instrument current
    let tail := Stream.suffixActualOf code environment instrument remaining (position + 1)
      (suffix_tail_fit bounded)
    let : Fintype actual.1 := actual.2.1
    let : Fintype head.1 := head.2.1
    let : Fintype tail.1 := tail.2.1
    actual.2.2.operator before outcome =
      tail.2.2.operator (head.2.2.record before outcome.1).1 outcome.2 *
        head.2.2.operator before outcome.1 := rfl

private lemma suffix_tags_step {ctx : RuntimeCtx .quantum} {bits : Nat}
    (code : Fin bits → Circuit model ctx ctx) (environment : model.Environment)
    (instrument : ∀ index, RecordedInstrument.Packed (code index) environment)
    (tag : ∀ index, (instrument index).1 → Fin 2)
    (remaining position : Nat) (bounded : position + (remaining + 1) ≤ bits)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) :
    let current : Fin bits := ⟨position, suffix_current_lt bounded⟩
    suffixTagsOf code environment instrument tag (remaining + 1) position bounded outcome =
      (tag current outcome.1, suffixTagsOf code environment instrument tag remaining (position + 1)
        (suffix_tail_fit bounded) outcome.2) := rfl

section SuffixInduction

variable {ctx : RuntimeCtx .quantum} {bits : Nat}
variable
    (selection : Fin bits → Fin (resultBits m ell))
    (code : Fin bits → Circuit model ctx ctx) (environment : model.Environment)
    (instrument : ∀ index, RecordedInstrument.Packed (code index) environment)
    (tag : ∀ index, (instrument index).1 → Fin 2)
    (scalar : ∀ index, (Store ctx × model.HiddenState) → (instrument index).1 → ℂ)
    (wires : (Physical.qubits (width + 1)).toQuantum.wires = ctx.quantumLayout.wires)
    (project : Store ctx → Store (KernelCtx caller noQuantum m ell width))
    (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1)) (unit : (ZMod N)ˣ)
    (weight : (remaining position : Nat) → (bounded : position + remaining ≤ bits) →
      (Store ctx × model.HiddenState) →
      (Stream.suffixActualOf code environment instrument remaining position bounded).1 → ℂ)
    (weightZero : ∀ position bounded before outcome, weight 0 position bounded before outcome = 1)
    (weightStep : ∀ remaining position (bounded : position + (remaining + 1) ≤ bits) before
      (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
        position bounded).1),
      let current : Fin bits := ⟨position, suffix_current_lt bounded⟩
      let head := instrument current
      let : Fintype head.1 := head.2.1
      weight (remaining + 1) position bounded before outcome =
        scalar current before outcome.1 *
          weight remaining (position + 1) (suffix_tail_fit bounded)
            (head.2.2.record before outcome.1).1 outcome.2)
    (kernel : SuffixKernel caller noQuantum m ell width N bits)
    (kernelZero : ∀ position bounded store, kernel 0 position bounded store () = 1)
    (kernelStep : ∀ remaining position (bounded : position + (remaining + 1) ≤ bits)
      store (measured : Fin 2) (readout : Bits remaining),
      let current : Fin bits := ⟨position, suffix_current_lt bounded⟩
      kernel (remaining + 1) position bounded store (measured, readout) =
        fun target source => ∑ bit : Fin 2,
          coefficientAt caller noQuantum m ell width selection current store measured bit *
            kernel remaining (position + 1) (suffix_tail_fit bounded)
              (store.write (OutputCell caller noQuantum m ell width selection current)
                (.finite measured)) readout target
              (Stream.movedSource N positive unit current.rev.val bit source))
    (valid : Store ctx × model.HiddenState → Prop)
    (stepValid : ∀ index,
      let stage := instrument index
      letI : Fintype stage.1 := stage.2.1
      ∀ before outcome, valid before → valid (stage.2.2.record before outcome).1)
    (stageWrite : ∀ index,
      let stage := instrument index
      letI : Fintype stage.1 := stage.2.1
      ∀ before outcome, project (stage.2.2.record before outcome).1.1 =
        (project before.1).write (resultCell caller noQuantum m ell (width + 1) (selection index))
          (.finite (tag index outcome)))
    (stageAction : ∀ index, NormalizedStageLaw caller noQuantum m ell width
      (instrument index) index selection N positive fitted unit wires project valid
      (tag index) (scalar index))

private def suffixKernelForOutcome (remaining position : Nat)
    (bounded : position + remaining ≤ bits) (before : Store ctx)
    (outcome : (Stream.suffixActualOf code environment instrument remaining position bounded).1) :
    Matrix (Fin N) (Fin N) ℂ :=
  kernel remaining position bounded (project before)
    (suffixTagsOf code environment instrument tag remaining position bounded outcome)

private def SuffixActionAt (remaining : Nat) : Prop :=
  ∀ (position : Nat) (bounded : position + remaining ≤ bits),
      let actual := Stream.suffixActualOf code environment instrument remaining position bounded
      ActualColumnLaw actual (width + 1) N fitted wires valid
        (weight remaining position bounded)
        (suffixKernelForOutcome caller noQuantum m ell width code environment instrument tag
          project N kernel remaining position bounded)

include weightZero kernelZero in
private lemma suffix_base :
    SuffixActionAt caller noQuantum m ell width code environment instrument tag wires project
      N fitted weight kernel valid 0 := by
  unfold SuffixActionAt
  intro position bounded actual
  unfold ActualColumnLaw
  intro _ before outcome _ Reference source reference
  unfold SourceColumn
  change (referenceLift Reference (1 : HilbertOperator ctx.register)).applyVec _ =
    weight 0 position bounded before outcome •
      Stream.sourceExpansion ctx (width + 1) wires N fitted Reference
      (fun target => kernel 0 position bounded (project before.1) () target source)
      reference
  rw [weightZero, kernelZero, one_smul]
  exact identity_source_column ctx (width + 1) N wires fitted Reference source reference

private def suffixKernelAtStore (remaining position : Nat)
    (bounded : position + remaining ≤ bits)
    (outcome : (Stream.suffixActualOf code environment instrument remaining position bounded).1)
    (stored : Store (KernelCtx caller noQuantum m ell width)) : Matrix (Fin N) (Fin N) ℂ :=
  kernel remaining position bounded stored
    (suffixTagsOf code environment instrument tag remaining position bounded outcome)

private lemma suffix_tail_column (remaining position : Nat)
    (bounded : position + remaining ≤ bits)
    (prior : SuffixActionAt caller noQuantum m ell width code environment instrument tag wires
      project N fitted weight kernel valid remaining)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument remaining position bounded).1)
    (legal : valid before) (projected : Store (KernelCtx caller noQuantum m ell width))
    (saved : project before.1 = projected) (Reference : Register) (source : Fin N)
    (reference : Reference.Index) :
    let actual := Stream.suffixActualOf code environment instrument remaining position bounded
    SourceColumn (width + 1) N fitted wires Reference source reference
      (packedColumnOperator actual before outcome)
      (weight remaining position bounded before outcome)
      (suffixKernelAtStore caller noQuantum m ell width code environment instrument tag
        N kernel remaining position bounded outcome projected) := by
  intro actual
  have readback := congrArg
    (suffixKernelAtStore caller noQuantum m ell width code environment instrument tag
      N kernel remaining position bounded outcome) saved
  have column := actual_column_at (prior position bounded) before outcome legal
    Reference source reference
  exact transfer_source_column (width + 1) N fitted wires Reference source reference rfl rfl
    readback.symm column

private def nextInput (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) : Store ctx × model.HiddenState :=
  let current : Fin bits := ⟨position, suffix_current_lt bounded⟩
  let head := instrument current
  let : Fintype head.1 := head.2.1
  (head.2.2.record before outcome.1).1

private def leadingOperator (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) : HilbertOperator ctx.register :=
  packedColumnOperator (ctx := ctx) (instrument ⟨position, suffix_current_lt bounded⟩)
    before outcome.1

private def trailingOperator (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) : HilbertOperator ctx.register :=
  let tail := Stream.suffixActualOf code environment instrument remaining (position + 1)
    (suffix_tail_fit bounded)
  let next := nextInput code environment instrument remaining position bounded before outcome
  packedColumnOperator (ctx := ctx) tail next outcome.2

private def nextSuffixOperator (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) : HilbertOperator ctx.register :=
  trailingOperator code environment instrument remaining position bounded before outcome *
    leadingOperator code environment instrument remaining position bounded before outcome

private def trailingWeight (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) : ℂ :=
  let next := nextInput code environment instrument remaining position bounded before outcome
  weight remaining (position + 1) (suffix_tail_fit bounded) next outcome.2

private def nextSuffixWeight (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) : ℂ :=
  scalar ⟨position, suffix_current_lt bounded⟩ before outcome.1 *
    trailingWeight code environment instrument weight remaining position bounded before outcome

private def summedKernel {N : Nat} (coefficient : Fin 2 → ℂ)
    (trailing : Matrix (Fin N) (Fin N) ℂ) (move : Fin 2 → Fin N → Fin N) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun target source => ∑ bit : Fin 2, coefficient bit * trailing target (move bit source)

private def nextTailKernel (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) : Matrix (Fin N) (Fin N) ℂ :=
  let current : Fin bits := ⟨position, suffix_current_lt bounded⟩
  let measured : Fin 2 := tag current outcome.1
  let stored : Store (KernelCtx caller noQuantum m ell width) := project before.1
  let update := writeMeasured caller noQuantum m ell width selection current stored measured
  let tailBound := suffix_tail_fit bounded
  let tailReadout := suffixTagsOf code environment instrument tag remaining (position + 1)
    tailBound outcome.2
  kernel remaining (position + 1) tailBound update tailReadout

private def scheduledMove (index : Fin bits) : Fin 2 → Fin N → Fin N :=
  fun bit input => Stream.movedSource N positive unit index.rev.val bit input

private def nextSuffixKernel (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) : Matrix (Fin N) (Fin N) ℂ :=
  let current : Fin bits := ⟨position, suffix_current_lt bounded⟩
  let coefficients : Fin 2 → ℂ :=
    coefficientAt caller noQuantum m ell width selection current (project before.1)
      (tag current outcome.1)
  summedKernel (N := N) coefficients
    (nextTailKernel caller noQuantum m ell width selection code environment instrument tag
      project N kernel remaining position bounded before outcome)
    (scheduledMove N positive unit current)

private abbrev ColumnData (ctx : RuntimeCtx .quantum) (N : Nat) :=
  HilbertOperator ctx.register × ℂ × Matrix (Fin N) (Fin N) ℂ

private def columnFromData (capacity N : Nat) (fits : N ≤ 2 ^ capacity)
    (wires : (Physical.qubits capacity).toQuantum.wires = ctx.quantumLayout.wires)
    (Reference : Register) (source : Fin N) (reference : Reference.Index)
    (data : ColumnData ctx N) : Prop :=
  SourceColumn capacity N fits wires Reference source reference data.1 data.2.1 data.2.2

private def nextColumnData (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) : ColumnData ctx N :=
  ⟨nextSuffixOperator code environment instrument remaining position bounded before outcome,
    nextSuffixWeight code environment instrument scalar weight remaining position bounded
      before outcome,
    nextSuffixKernel caller noQuantum m ell width selection code environment instrument tag
      project N positive unit kernel remaining position bounded before outcome⟩

private def recordedColumnData (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) : ColumnData ctx N :=
  ⟨packedColumnOperator (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded) before outcome,
    weight (remaining + 1) position bounded before outcome,
    suffixKernelForOutcome caller noQuantum m ell width code environment instrument tag project
      N kernel (remaining + 1) position bounded before.1 outcome⟩

private def NextSourceColumn (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) (Reference : Register) (source : Fin N)
    (reference : Reference.Index) : Prop :=
  columnFromData (width + 1) N fitted wires Reference source reference
    (nextColumnData caller noQuantum m ell width selection code environment instrument tag
      scalar project N positive unit weight kernel remaining position bounded before outcome)

include kernelStep in
private lemma recorded_kernel_step (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) :
    suffixKernelForOutcome caller noQuantum m ell width code environment instrument tag project
      N kernel (remaining + 1) position bounded before.1 outcome =
    nextSuffixKernel caller noQuantum m ell width selection code environment instrument tag project
      N positive unit kernel remaining position bounded before outcome := by
  let current : Fin bits := ⟨position, suffix_current_lt bounded⟩
  let tailReadout := suffixTagsOf code environment instrument tag remaining (position + 1)
    (suffix_tail_fit bounded) outcome.2
  have tags := suffix_tags_step code environment instrument tag remaining position bounded outcome
  have step := kernelStep remaining position bounded (project before.1) (tag current outcome.1)
    tailReadout
  exact (congrArg (kernel (remaining + 1) position bounded (project before.1)) tags).trans step

private lemma recorded_next_operator (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) :
    packedColumnOperator (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded) before outcome =
      nextSuffixOperator code environment instrument remaining position bounded before outcome := by
  unfold nextSuffixOperator leadingOperator trailingOperator nextInput packedColumnOperator
  exact suffix_operator_step code environment instrument remaining position bounded before outcome

include weightStep in
private lemma recorded_next_weight (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) :
    weight (remaining + 1) position bounded before outcome =
      nextSuffixWeight code environment instrument scalar weight remaining position bounded
        before outcome := by
  unfold nextSuffixWeight trailingWeight nextInput
  exact weightStep remaining position bounded before outcome

include weightStep kernelStep in
private lemma recordedColumnData_eq (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) :
    recordedColumnData caller noQuantum m ell width code environment instrument tag
      project N weight kernel remaining position bounded before outcome =
    nextColumnData caller noQuantum m ell width selection code environment instrument tag
      scalar project N positive unit weight kernel remaining position bounded before outcome := by
  unfold recordedColumnData nextColumnData
  exact Prod.ext
    (recorded_next_operator code environment instrument remaining position bounded before outcome)
    (Prod.ext
      (recorded_next_weight code environment instrument scalar weight weightStep remaining
        position bounded before outcome)
      (recorded_kernel_step caller noQuantum m ell width selection code environment instrument
        tag project N positive unit kernel kernelStep remaining position bounded before outcome))

include weightStep kernelStep in
private lemma recorded_next_column (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) (Reference : Register) (source : Fin N)
    (reference : Reference.Index)
    (expanded : NextSourceColumn caller noQuantum m ell width selection code environment
      instrument tag scalar wires project N positive fitted unit weight kernel
      remaining position bounded before outcome Reference source reference) :
    columnFromData (width + 1) N fitted wires Reference source reference
      (recordedColumnData caller noQuantum m ell width code environment instrument tag
        project N weight kernel remaining position bounded before outcome) :=
  Eq.mpr (congrArg (columnFromData (width + 1) N fitted wires Reference source reference)
    (recordedColumnData_eq caller noQuantum m ell width selection code environment instrument
      tag scalar project N positive unit weight weightStep kernel kernelStep
      remaining position bounded before outcome)) expanded

include stepValid stageWrite in
private lemma next_tail_column (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (prior : SuffixActionAt caller noQuantum m ell width code environment instrument tag wires
      project N fitted weight kernel valid remaining)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) (legal : valid before) (Reference : Register)
    (source : Fin N) (reference : Reference.Index) :
    SourceColumn (ctx := ctx) (width + 1) N fitted wires Reference source reference
      (trailingOperator code environment instrument remaining position bounded before outcome)
      (trailingWeight code environment instrument weight remaining position bounded before outcome)
      (nextTailKernel caller noQuantum m ell width selection code environment instrument tag
        project N kernel remaining position bounded before outcome) := by
  let current : Fin bits := ⟨position, suffix_current_lt bounded⟩
  let next := nextInput code environment instrument remaining position bounded before outcome
  let observed : Fin 2 := tag current outcome.1
  let newStore : Store (KernelCtx caller noQuantum m ell width) :=
    writeMeasured caller noQuantum m ell width selection current (project before.1) observed
  have nextLegal : valid next := stepValid current before outcome.1 legal
  have saved : project next.1 = newStore := stageWrite current before outcome.1
  exact suffix_tail_column caller noQuantum m ell width code environment instrument tag
    wires project N fitted weight kernel valid remaining (position + 1) (suffix_tail_fit bounded)
    prior next outcome.2 nextLegal newStore saved Reference source reference

include stageAction in
private lemma next_head_column (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) (legal : valid before) (Reference : Register)
    (source : Fin N) (reference : Reference.Index) :
    let current : Fin bits := ⟨position, suffix_current_lt bounded⟩
    let leading := leadingOperator code environment instrument remaining position bounded
      before outcome
    let coeff : Fin 2 → ℂ := coefficientAt caller noQuantum m ell width selection current
      (project before.1) (tag current outcome.1)
    LeadingColumn (ctx := ctx) (width + 1) N wires positive fitted unit current.rev.val
      Reference source reference leading (scalar current before outcome.1) coeff :=
  stageAction ⟨position, suffix_current_lt bounded⟩ before outcome.1 legal
    Reference source reference

include stepValid stageWrite stageAction in
private lemma composed_next_column (remaining position : Nat)
    (bounded : position + (remaining + 1) ≤ bits)
    (prior : SuffixActionAt caller noQuantum m ell width code environment instrument tag wires
      project N fitted weight kernel valid remaining)
    (before : Store ctx × model.HiddenState)
    (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
      position bounded).1) (legal : valid before) (Reference : Register)
    (source : Fin N) (reference : Reference.Index) :
    NextSourceColumn caller noQuantum m ell width selection code environment instrument tag
      scalar wires project N positive fitted unit weight kernel
      remaining position bounded before outcome Reference source reference := by
  let current : Fin bits := ⟨position, suffix_current_lt bounded⟩
  let firstOp := leadingOperator code environment instrument remaining position bounded
    before outcome
  let lastOp := trailingOperator code environment instrument remaining position bounded
    before outcome
  let lastScalar := trailingWeight code environment instrument weight remaining position bounded
    before outcome
  let lastKernel := nextTailKernel caller noQuantum m ell width selection code environment
    instrument tag project N kernel remaining position bounded before outcome
  have head := next_head_column caller noQuantum m ell width selection code environment
    instrument tag scalar wires project N positive fitted unit valid stageAction remaining
    position bounded before outcome legal Reference source reference
  refine compose_scaled_stage ctx (width + 1) N wires positive fitted unit current.rev.val
    firstOp lastOp (scalar current before outcome.1) lastScalar
    (coefficientAt caller noQuantum m ell width selection current (project before.1)
      (tag current outcome.1)) lastKernel Reference source reference head ?_
  intro label
  exact next_tail_column caller noQuantum m ell width selection code environment
    instrument tag wires project N fitted weight kernel valid stepValid stageWrite remaining
    position bounded prior before outcome legal Reference label reference

include weightStep kernelStep stepValid stageWrite stageAction in
private lemma suffix_next (remaining : Nat)
    (prior : SuffixActionAt caller noQuantum m ell width code environment instrument tag wires
      project N fitted weight kernel valid remaining) :
    SuffixActionAt caller noQuantum m ell width code environment instrument tag wires project
      N fitted weight kernel valid (remaining + 1) := by
  unfold SuffixActionAt
  intro position bounded actual
  unfold ActualColumnLaw
  intro _ before outcome legal Reference source reference
  exact recorded_next_column caller noQuantum m ell width selection code environment instrument
    tag scalar wires project N positive fitted unit weight weightStep kernel kernelStep
    remaining position bounded before outcome Reference source reference
    (composed_next_column caller noQuantum m ell width selection code environment instrument
      tag scalar wires project N positive fitted unit weight kernel valid stepValid stageWrite
      stageAction remaining position bounded prior before outcome legal Reference source reference)

end SuffixInduction

private lemma suffix_scalar_action_of {ctx : RuntimeCtx .quantum} {bits : Nat}
    (selection : Fin bits → Fin (resultBits m ell))
    (code : Fin bits → Circuit model ctx ctx) (environment : model.Environment)
    (instrument : ∀ index, RecordedInstrument.Packed (code index) environment)
    (tag : ∀ index, (instrument index).1 → Fin 2)
    (scalar : ∀ index, (Store ctx × model.HiddenState) → (instrument index).1 → ℂ)
    (wires : (Physical.qubits (width + 1)).toQuantum.wires = ctx.quantumLayout.wires)
    (project : Store ctx → Store (KernelCtx caller noQuantum m ell width))
    (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1)) (unit : (ZMod N)ˣ)
    (weight : (remaining position : Nat) → (bounded : position + remaining ≤ bits) →
      (Store ctx × model.HiddenState) →
      (Stream.suffixActualOf code environment instrument remaining position bounded).1 → ℂ)
    (weightZero : ∀ position bounded before outcome, weight 0 position bounded before outcome = 1)
    (weightStep : ∀ remaining position (bounded : position + (remaining + 1) ≤ bits) before
      (outcome : (Stream.suffixActualOf code environment instrument (remaining + 1)
        position bounded).1),
      let current : Fin bits := ⟨position, suffix_current_lt bounded⟩
      let head := instrument current
      let : Fintype head.1 := head.2.1
      weight (remaining + 1) position bounded before outcome =
        scalar current before outcome.1 *
          weight remaining (position + 1) (suffix_tail_fit bounded)
            (head.2.2.record before outcome.1).1 outcome.2)
    (kernel : SuffixKernel caller noQuantum m ell width N bits)
    (kernelZero : ∀ position bounded store, kernel 0 position bounded store () = 1)
    (kernelStep : ∀ remaining position (bounded : position + (remaining + 1) ≤ bits)
      store (measured : Fin 2) (readout : Bits remaining),
      let current : Fin bits := ⟨position, suffix_current_lt bounded⟩
      kernel (remaining + 1) position bounded store (measured, readout) =
        fun target source => ∑ bit : Fin 2,
          coefficientAt caller noQuantum m ell width selection current store measured bit *
            kernel remaining (position + 1) (suffix_tail_fit bounded)
              (store.write (OutputCell caller noQuantum m ell width selection current)
                (.finite measured)) readout target
              (Stream.movedSource N positive unit current.rev.val bit source))
    (valid : Store ctx × model.HiddenState → Prop)
    (stepValid : ∀ index,
      let stage := instrument index
      letI : Fintype stage.1 := stage.2.1
      ∀ before outcome, valid before → valid (stage.2.2.record before outcome).1)
    (stageWrite : ∀ index,
      let stage := instrument index
      letI : Fintype stage.1 := stage.2.1
      ∀ before outcome, project (stage.2.2.record before outcome).1.1 =
        (project before.1).write (resultCell caller noQuantum m ell (width + 1) (selection index))
          (.finite (tag index outcome)))
    (stageAction : ∀ index, NormalizedStageLaw caller noQuantum m ell width
      (instrument index) index selection N positive fitted unit wires project valid
      (tag index) (scalar index)) :
    ∀ (remaining position : Nat) (bounded : position + remaining ≤ bits),
      let actual := Stream.suffixActualOf code environment instrument remaining position bounded
      ActualColumnLaw actual (width + 1) N fitted wires valid
        (weight remaining position bounded)
        (fun store outcome => kernel remaining position bounded (project store)
          (suffixTagsOf code environment instrument tag remaining position bounded outcome)) := by
  intro remaining
  induction remaining with
  | zero =>
      exact suffix_base caller noQuantum m ell width code environment instrument tag
        wires project N fitted weight weightZero kernel kernelZero valid
  | succ remaining previous =>
      exact suffix_next caller noQuantum m ell width selection code environment instrument tag
        scalar wires project N positive fitted unit weight weightStep kernel kernelStep valid
        stepValid stageWrite stageAction remaining previous

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
