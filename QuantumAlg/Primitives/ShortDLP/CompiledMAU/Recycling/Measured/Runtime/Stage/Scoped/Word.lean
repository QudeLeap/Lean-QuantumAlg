/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Execution.Context.Embedding.Workspace
import all QuantumAlg.Core.Execution.Instrument.Sequence
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Program
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Scoped

/-! # Exact word action of a stage with the live inverse workspace -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage

open Execution Execution.Instrument EncodedBit.MeasuredUncompute
open MAU.Addition.Gidney.Measured.Instruction
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Exponentiation.Gidney.Measured.Runtime

noncomputable section

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

private abbrev Outer := StageCtx caller noQuantum m ell (width + 1)

private abbrev Inner := Inputs.Ctx (Outer caller noQuantum m ell width) (width + 1)

private abbrev inverseExtension : ClassicalWorkspace.WorkspacePrefix
    (Outer caller noQuantum m ell width) (Inner caller noQuantum m ell width) :=
  Inputs.extension (width := width + 1)

private lemma basis_self {count : Nat} (layout : QuantumLayout count)
    (equal : layout.wires = layout.wires) (label : layout.Basis) :
    basisOfEqualWires layout layout equal label = label := by
  funext index
  apply Fin.ext
  have position : positionsOfEqualWires layout layout equal index = index := Fin.ext rfl
  exact (congrArg (fun i => ((basisOfEqualWires layout layout equal label) i).val)
    position.symm).trans (basisOfEqualWires_value layout layout equal label index)

/-- The three actual classical cells leave each quantum matrix entry unchanged. -/
private lemma placed_matrix_value
    (matrix : HilbertOperator (Outer caller noQuantum m ell width).register) :
    Instrument.WorkspacePrefix.placedMatrix
      (inverseExtension caller noQuantum m ell width) matrix = matrix := by
  let ctx := Outer caller noQuantum m ell width
  let extension := inverseExtension caller noQuantum m ell width
  let equal : ctx.quantumLayout.wires = ctx.quantumLayout.wires :=
    @Instrument.WorkspacePrefix.wires (Outer caller noQuantum m ell width)
      (Inner caller noQuantum m ell width) extension
  let basis := basisOfEqualWires ctx.quantumLayout ctx.quantumLayout equal
  have same (label : ctx.register.Index) : basis.symm label = label := by
    apply basis.injective
    rw [Equiv.apply_symm_apply]
    exact (basis_self ctx.quantumLayout equal label).symm
  ext row column
  change matrix (basis.symm row) (basis.symm column) = matrix row column
  rw [same row, same column]

private lemma head_record_in (environment : model.Environment)
    (original : Store (Inner caller noQuantum m ell width) × model.HiddenState) :
    let extension := inverseExtension caller noQuantum m ell width
    let head := Instrument.embedWorkspacePrefix extension
      (headInstrument caller noQuantum m ell (width + 1) environment)
    (head.recorded.record original ()).1 = original := by
  dsimp only
  let split := (inverseExtension caller noQuantum m ell width).contextEmbedding.store
  change (split.symm (split original.1), original.2) = original
  rw [Equiv.symm_apply_apply, Prod.mk.eta]

private def scopedHeadRecord (environment : model.Environment)
    (original : Store (Inner caller noQuantum m ell width) × model.HiddenState) :
    Store (Inner caller noQuantum m ell width) × model.HiddenState :=
  let extension := inverseExtension caller noQuantum m ell width
  let head := Instrument.embedWorkspacePrefix extension
    (headInstrument caller noQuantum m ell (width + 1) environment)
  (head.recorded.record original ()).1

/-- Unfold the two actual compositions once, before changing the preserved stores. -/
private lemma positive_operator_recorded (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (Outer caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (modulus : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 2)))
    (position : Fin bits) (environment : model.Environment) :
    let extension := inverseExtension caller noQuantum m ell width
    let chosen := actualIn caller noQuantum m ell (width + 1) extension inverse outputs
      base modulus position environment
    let child := Power.positiveActual (oracles := .empty) (services := .empty)
      (Physical.layout (width + 1)) (Physical.qubits (width + 1))
      (placed_wires caller noQuantum m ell (width + 1) extension) base modulus
      position.rev.val environment
    letI : Fintype chosen.1 := chosen.2.1
    let : Fintype child.1 := child.2.1
    ∀ original outcome,
      let afterHead := scopedHeadRecord caller noQuantum m ell width environment original
      let afterPower := (child.2.2.record afterHead outcome.2.1).1.1
      let feedbackStore := (extension.contextEmbedding.store afterPower).1
      let tail := tailOperator caller noQuantum m ell (width + 1) inverse outputs position
        environment feedbackStore outcome.2.2
      let head : HilbertOperator (Outer caller noQuantum m ell width).register :=
        (single caller noQuantum m ell (width + 1) Gate.HOp).matrix environment.quantum
      let placed := Instrument.WorkspacePrefix.placedMatrix extension
      chosen.2.2.operator original outcome =
        placed tail * child.2.2.operator afterHead outcome.2.1 * placed head := by
  dsimp only
  intro original outcome
  rfl

/-- The real stage matrix uses the scoped power and restored outer Store for feedback. -/
private lemma positive_operator_in (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (Outer caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (modulus : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 2)))
    (position : Fin bits) (environment : model.Environment) :
    let extension := inverseExtension caller noQuantum m ell width
    let chosen := actualIn caller noQuantum m ell (width + 1) extension inverse outputs
      base modulus position environment
    let child := Power.positiveActual (oracles := .empty) (services := .empty)
      (Physical.layout (width + 1)) (Physical.qubits (width + 1))
      (placed_wires caller noQuantum m ell (width + 1) extension) base modulus
      position.rev.val environment
    letI : Fintype chosen.1 := chosen.2.1
    let : Fintype child.1 := child.2.1
    ∀ original outcome, chosen.2.2.operator original outcome =
      (show HilbertOperator (Inner caller noQuantum m ell width).register from
        tailOperator caller noQuantum m ell (width + 1) inverse outputs position environment
          (extension.contextEmbedding.store original.1).1 outcome.2.2) *
        child.2.2.operator original outcome.2.1 *
        (show HilbertOperator (Inner caller noQuantum m ell width).register from
          ((single caller noQuantum m ell (width + 1) Gate.HOp).matrix environment.quantum :
            HilbertOperator (Outer caller noQuantum m ell width).register)) := by
  dsimp only
  intro original outcome
  let extension := inverseExtension caller noQuantum m ell width
  let placed := Instrument.WorkspacePrefix.placedMatrix extension
  let split := extension.contextEmbedding.store
  let sameWires := placed_wires caller noQuantum m ell (width + 1) extension
  let child := Power.positiveActual (oracles := .empty) (services := .empty)
    (Physical.layout (width + 1)) (Physical.qubits (width + 1)) sameWires
    base modulus position.rev.val environment
  let : Fintype child.1 := child.2.1
  have sameStore := Power.power_positive_store (oracles := .empty) (services := .empty)
    (Physical.layout (width + 1)) (Physical.qubits (width + 1)) sameWires
    base modulus position.rev.val environment original outcome.2.1
  let afterHead := scopedHeadRecord caller noQuantum m ell width environment original
  let tail (store : Store (Inner caller noQuantum m ell width)) :=
    tailOperator caller noQuantum m ell (width + 1) inverse outputs position environment
      (split store).1 outcome.2.2
  let hadamard : HilbertOperator (Outer caller noQuantum m ell width).register :=
    (single caller noQuantum m ell (width + 1) Gate.HOp).matrix environment.quantum
  refine (positive_operator_recorded caller noQuantum m ell width inverse outputs base modulus
    position environment original outcome).trans ?_
  have headEq : afterHead = original :=
    head_record_in caller noQuantum m ell width environment original
  have returned : (child.2.2.record afterHead outcome.2.1).1.1 = original.1 :=
    (congrArg (fun input => (child.2.2.record input outcome.2.1).1.1) headEq).trans sameStore
  have tailEq : placed (tail (child.2.2.record afterHead outcome.2.1).1.1) = tail original.1 :=
    (congrArg (fun store => placed (tail store)) returned).trans
      (placed_matrix_value caller noQuantum m ell width (tail original.1))
  have headPlaced : placed hadamard = hadamard :=
    placed_matrix_value caller noQuantum m ell width hadamard
  have powerEq := congrArg (fun input => child.2.2.operator input outcome.2.1) headEq
  let current := Inner caller noQuantum m ell width
  exact (congrArg₂ (fun left center : HilbertOperator current.register =>
    left * center * placed hadamard) tailEq powerEq).trans
    (congrArg (fun right : HilbertOperator (Inner caller noQuantum m ell width).register =>
      (show HilbertOperator (Inner caller noQuantum m ell width).register from tail original.1) *
        child.2.2.operator original outcome.2.1 * right) headPlaced)

/-- Only the physical measured output changes, while the complete inverse frame
survives every actual branch of the stage. -/
lemma stage_store_in (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (Outer caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (modulus : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 2)))
    (position : Fin bits) (environment : model.Environment) :
    let extension := inverseExtension caller noQuantum m ell width
    let chosen := actualIn caller noQuantum m ell (width + 1) extension inverse outputs
      base modulus position environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome,
      let split := extension.contextEmbedding.store
      let before := split original.1
      (chosen.2.2.record original outcome).1.1 =
        split.symm (before.1.write
          (finiteOutput (control_qubit caller noQuantum m ell (width + 1)) (outputs position))
          (.finite outcome.2.2), before.2) := by
  dsimp only
  intro original outcome
  let extension := inverseExtension caller noQuantum m ell width
  let split := extension.contextEmbedding.store
  let head := Instrument.embedWorkspacePrefix extension
    (headInstrument caller noQuantum m ell (width + 1) environment)
  let afterHead := (head.recorded.record original ()).1
  let sameWires := placed_wires caller noQuantum m ell (width + 1) extension
  let child := Power.positiveActual (oracles := .empty) (services := .empty)
    (Physical.layout (width + 1)) (Physical.qubits (width + 1)) sameWires
    base modulus position.rev.val environment
  let : Fintype child.1 := child.2.1
  have headEq : afterHead = original :=
    head_record_in caller noQuantum m ell width environment original
  have sameStore := Power.power_positive_store (oracles := .empty) (services := .empty)
    (Physical.layout (width + 1)) (Physical.qubits (width + 1)) sameWires
    base modulus position.rev.val environment original outcome.2.1
  let output := finiteOutput (control_qubit caller noQuantum m ell (width + 1)) (outputs position)
  let update (store : Store (Inner caller noQuantum m ell width)) :=
    split.symm ((split store).1.write output (.finite outcome.2.2), (split store).2)
  change update (child.2.2.record afterHead outcome.2.1).1.1 = update original.1
  rw [headEq, sameStore]

/-- The real outer inputs and their lexical lifts use the exact same typed storage leaves. -/
private lemma inverse_extension_input {shape : CShape}
    (ref : CInputRef (Outer caller noQuantum m ell width) shape) :
    (inverseExtension caller noQuantum m ell width).contextEmbedding.input ref =
      Inputs.input (width := width + 1) ref := by
  induction ref with
  | storage ref =>
      change CInputRef.storage _ = CInputRef.storage _
      apply congrArg CInputRef.storage
      exact CStorageRef.storageRef_eq_of_key _ _ rfl
  | product left right leftIH rightIH => exact congrArg₂ CInputRef.product leftIH rightIH
  | fixedVector entries entriesIH => exact congrArg CInputRef.fixedVector (funext entriesIH)
  | first ref ih => exact congrArg CInputRef.first ih
  | second ref ih => exact congrArg CInputRef.second ih
  | vectorGet ref index ih => exact congrArg (fun input => CInputRef.vectorGet input index) ih
  | bitsGet ref index ih => exact congrArg (fun input => CInputRef.bitsGet input index) ih
  | wordBitGet ref index ih => exact congrArg (fun input => CInputRef.wordBitGet input index) ih

/-- A stage retains every structural outer input disjoint from its actual measured cell. -/
lemma stage_outer_read_in (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (Outer caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (modulus : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 2)))
    (position : Fin bits) (environment : model.Environment) {shape : CShape}
    (observed : CInputRef (Outer caller noQuantum m ell width) shape)
    (disjoint : (outputs position).key ∉ observed.storageKeys) :
    let extension := inverseExtension caller noQuantum m ell width
    let chosen := actualIn caller noQuantum m ell (width + 1) extension inverse outputs
      base modulus position environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.1.read (Inputs.input observed) =
      original.1.read (Inputs.input observed) := by
  dsimp only
  intro original outcome
  rw [stage_store_in caller noQuantum m ell width inverse outputs base modulus position environment
    original outcome, ← inverse_extension_input caller noQuantum m ell width observed]
  let placement := (inverseExtension caller noQuantum m ell width).contextEmbedding
  let before := placement.store original.1
  rw [placement.contextEmbedding_input_read, Store.read_write_of_not_mem_storageKeys _ _ _ _
    (by simpa only [finiteOutput_key] using disjoint)]
  have prior := placement.contextEmbedding_input_read before.1 before.2 observed
  simpa only [before, Prod.mk.eta, Equiv.symm_apply_apply] using prior.symm

/-- The complete resident frame is unchanged in each outcome of the actual stage. -/
lemma stage_frame_read_in (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (Outer caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (modulus : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 2)))
    (position : Fin bits) (environment : model.Environment) {shape : CShape}
    (observed : CInputRef (inverseExtension caller noQuantum m ell width).residentFrame shape) :
    let extension := inverseExtension caller noQuantum m ell width
    let chosen := actualIn caller noQuantum m ell (width + 1) extension inverse outputs
      base modulus position environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome,
      let operand := extension.contextEmbedding.frameInput observed
      (chosen.2.2.record original outcome).1.1.read operand = original.1.read operand := by
  dsimp only
  intro original outcome
  rw [stage_store_in caller noQuantum m ell width inverse outputs base modulus position environment
    original outcome]
  let embedding := (inverseExtension caller noQuantum m ell width).contextEmbedding
  let before := embedding.store original.1
  let output := finiteOutput (control_qubit caller noQuantum m ell (width + 1)) (outputs position)
  exact (embedding.frameInput_read (before.1.write output (.finite outcome.2.2)) before.2
    observed).trans (embedding.split_frameInput_read original.1 observed).symm

/-- The scoped word action retains the real outcome, the actual feedback Store
and every Reference coordinate on the original physical bank. -/
def actualWordImageIn (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (Outer caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (modulus : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 2)))
    (position : Fin bits) (environment : model.Environment)
    (original : Store (Inner caller noQuantum m ell width) × model.HiddenState)
    (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1)) (unit : (ZMod N)ˣ)
    (Reference : Register) (initial : Fin 2) (input : Fin (2 ^ (width + 1)))
    (reference : Reference.Index)
    (outcome : (actualIn caller noQuantum m ell (width + 1)
      (inverseExtension caller noQuantum m ell width) inverse outputs base modulus position
      environment).1) : HilbertVector ((Inner caller noQuantum m ell width).register.prod
        Reference) :=
  let outer := Outer caller noQuantum m ell width
  let inner := Inner caller noQuantum m ell width
  let extension := inverseExtension caller noQuantum m ell width
  let sameWires := context_wires caller noQuantum m ell (width + 1)
  stageImageVector outer (width + 1) sameWires Reference N positive fitted unit position.rev.val
    initial input reference (EncodedPower.powerScalar inner width base modulus position.rev.val
      environment original)
    (feedbackScalar caller noQuantum m ell (width + 1) inverse outputs position position.val
      le_rfl (extension.contextEmbedding.store original.1).1)
    (placedOutcome (Physical.layout (width + 1)).control (Physical.qubits (width + 1)) outer
      sameWires outcome.2.2)

/-- The real scoped stage gives the same physical head/tail action around its paid power. -/
lemma stage_word_image_in (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (Outer caller noQuantum m ell width) (.finite 2))
    (base : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 1)))
    (modulus : CInputRef (Inner caller noQuantum m ell width) (.unsignedWord (width + 2)))
    (position : Fin bits) (environment : model.Environment)
    (original : Store (Inner caller noQuantum m ell width) × model.HiddenState)
    (N : Nat) (modulusValue : (original.1.read modulus).toNat = N)
    (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1)) (unit : (ZMod N)ˣ)
    (baseValue : (original.1.read base).toNat = (unit : ZMod N).val) :
    let extension := inverseExtension caller noQuantum m ell width
    let chosen := actualIn caller noQuantum m ell (width + 1) extension inverse outputs
      base modulus position environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ outcome, chosen.2.2.operator original outcome = 0 ∨
      ∀ (Reference : Register) (initial : Fin 2) (input : Fin (2 ^ (width + 1)))
        (reference : Reference.Index), input.val < N →
      HilbertOperator.applyVec (R := (Inner caller noQuantum m ell width).register.prod Reference)
        (referenceLift Reference (chosen.2.2.operator original outcome))
        (EncodedPower.wordKet (Inner caller noQuantum m ell width) (width + 1)
          (placed_wires caller noQuantum m ell (width + 1) extension)
          Reference initial input reference) =
      actualWordImageIn caller noQuantum m ell width inverse outputs base modulus position
        environment original N positive fitted unit Reference initial input reference outcome := by
  subst N
  dsimp only
  intro outcome
  let outer := Outer caller noQuantum m ell width
  let inner := Inner caller noQuantum m ell width
  let extension := inverseExtension caller noQuantum m ell width
  let sameWires := placed_wires caller noQuantum m ell (width + 1) extension
  have factor := positive_operator_in caller noQuantum m ell width inverse outputs base modulus
    position environment original outcome
  have power := EncodedPower.power_word_ket inner width sameWires base modulus position.rev.val
    environment original positive fitted unit baseValue outcome.2.1
  rcases power with zero | acted
  · left
    exact factor.trans (sandwich_zero (R := inner.register) _ _ _ zero)
  · right
    have action := physical_word_image caller noQuantum m ell (width + 1) inverse outputs
      position environment (extension.contextEmbedding.store original.1).1 outcome.2.2
      (original.1.read modulus).toNat positive fitted unit position.rev.val
      (EncodedPower.powerScalar inner width base modulus position.rev.val environment original)
      acted
    intro Reference initial input reference canonical
    let ket : HilbertVector (inner.register.prod Reference) :=
      EncodedPower.wordKet inner (width + 1) sameWires Reference initial input reference
    refine (reference_apply_congr (Local := inner.register) factor Reference ket).trans ?_
    exact action Reference initial input reference canonical

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage
