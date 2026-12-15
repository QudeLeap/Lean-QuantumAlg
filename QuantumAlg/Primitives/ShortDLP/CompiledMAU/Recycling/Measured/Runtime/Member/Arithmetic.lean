/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Prefix
import all QuantumAlg.Core.Execution.Classical.Workspace.Prefix.Embedding
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Readout.Chronological
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Program
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Record
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Scoped.Word
import all QuantumAlg.Util.ZModUnits

/-! # Original operands and separate retained output families of the runtime member -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

open Execution Execution.Instrument ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured

noncomputable section

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

/-- Actual keys of the two streams belong to disjoint intervals of the measured bank. -/
lemma first_second_distinct (first : Fin (ell + m)) (second : Fin ell) :
    (firstCell caller noQuantum m ell width first).key ≠
      (secondCell caller noQuantum m ell width second).key := by
  intro same
  have indices : Fin.castAdd ell first = Fin.natAdd (ell + m) second :=
    resultCell_key_injective caller noQuantum m ell width same
  have values : first.val = (ell + m) + second.val := congrArg Fin.val indices
  have original := first.isLt
  omega

/-- The true paid producer supplies the inverse of the actual coprime target
to the real input of the second stream. -/
lemma inverseActual_value (target : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment)
    (before : Store (ScopedCtx caller noQuantum m ell width) × model.HiddenState) :
    let modulusRead := Inputs.input (Stream.input caller noQuantum m ell width modulus)
    let targetRead := Inputs.input (Stream.input caller noQuantum m ell width target)
    let N := (before.1.read modulusRead).toNat
    let raw := (before.1.read targetRead).toNat
    ∀ (_positive : 0 < N) (_fitted : N ≤ 2 ^ width) (coprime : Nat.Coprime raw N),
      let produced := (inverseActual caller noQuantum m ell width target modulus
        environment).record before ()
      (produced.1.1.read (.storage (Inputs.status (width := width)).toCStorageRef)) = .bit true ∧
        (produced.1.1.read (inverseRead caller noQuantum m ell width)).toNat =
          (((ModularMultiplication.unitOfCoprime coprime)⁻¹ : (ZMod N)ˣ) : ZMod N).val := by
  intro modulusRead targetRead N raw positive fitted coprime
  exact Inputs.raw_coprime_actual (Stream.input caller noQuantum m ell width target)
    (Stream.input caller noQuantum m ell width modulus) environment before positive fitted coprime

/-- The paid producer preserves the original modulus read used by the second sequence. -/
lemma inverseActual_modulus (target : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment)
    (before : Store (ScopedCtx caller noQuantum m ell width) × model.HiddenState) :
    let modulusRead := Inputs.input (Stream.input caller noQuantum m ell width modulus)
    let produced := (inverseActual caller noQuantum m ell width target modulus
      environment).record before ()
    produced.1.1.read modulusRead = before.1.read modulusRead := by
  exact Inputs.record_input_read (Stream.input caller noQuantum m ell width target)
    (Stream.input caller noQuantum m ell width modulus) environment before
    (Stream.input caller noQuantum m ell width modulus)

/-- A second-stream stage consumes the actual inverse of the original target,
with exponent index from the original `Fin ell` schedule. -/
lemma second_stage_word_image (target : CInputRef caller (.unsignedWord (width + 1)))
    (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)
    (before : Store (ScopedCtx caller noQuantum m ell (width + 1)) × model.HiddenState)
    (position : Fin ell) :
    let modulusRead := Inputs.input (Stream.input caller noQuantum m ell (width + 1) modulus)
    let targetRead := Inputs.input (Stream.input caller noQuantum m ell (width + 1) target)
    let N := (before.1.read modulusRead).toNat
    let raw := (before.1.read targetRead).toNat
    let produced := (inverseActual caller noQuantum m ell (width + 1) target modulus
      environment).record before ()
    let outputs := secondCell caller noQuantum m ell (width + 1)
    let base := inverseRead caller noQuantum m ell (width + 1)
    let extension := Inputs.extension (ctx := Ctx caller noQuantum m ell (width + 1))
      (width := width + 1)
    let chosen := Stage.actualIn caller noQuantum m ell (width + 1) extension true outputs
      base modulusRead position environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1)) (coprime : Nat.Coprime raw N) outcome,
      let unit := (ModularMultiplication.unitOfCoprime coprime)⁻¹
      chosen.2.2.operator produced.1 outcome = 0 ∨
      ∀ (Reference : Register) (initial : Fin 2) (input : Fin (2 ^ (width + 1)))
        (reference : Reference.Index), input.val < N →
      HilbertOperator.applyVec
        (R := (ScopedCtx caller noQuantum m ell (width + 1)).register.prod Reference)
        (referenceLift Reference (chosen.2.2.operator produced.1 outcome))
        (EncodedPower.wordKet (ScopedCtx caller noQuantum m ell (width + 1)) (width + 1)
          (Stage.placed_wires caller noQuantum m ell (width + 1) extension)
          Reference initial input reference) =
      Stage.actualWordImageIn caller noQuantum m ell width true outputs base modulusRead position
        environment produced.1 N positive fitted unit Reference initial input reference
        outcome := by
  dsimp only
  intro positive fitted coprime outcome
  have baseValue := (inverseActual_value caller noQuantum m ell (width + 1) target modulus
    environment before positive fitted coprime).2
  have modulusValue := congrArg CShape.Value.toNat
    (inverseActual_modulus caller noQuantum m ell (width + 1) target modulus environment before)
  exact Stage.stage_word_image_in caller noQuantum m ell width true
    (secondCell caller noQuantum m ell (width + 1))
    (inverseRead caller noQuantum m ell (width + 1))
    (Inputs.input (Stream.input caller noQuantum m ell (width + 1) modulus)) position environment
    ((inverseActual caller noQuantum m ell (width + 1) target modulus environment).record
      before ()).1 _ modulusValue positive fitted _ baseValue outcome

private lemma inverse_frame_input :
    let extension := Inputs.extension (ctx := Ctx caller noQuantum m ell width) (width := width)
    ∃ ref : CInputRef extension.residentFrame (.unsignedWord width),
      extension.contextEmbedding.frameInput ref = inverseRead caller noQuantum m ell width := by
  dsimp only
  let outer := Ctx caller noQuantum m ell width
  let extension := Inputs.extension (ctx := outer) (width := width)
  let key := (Inputs.WordCtx outer width).canonicalFreshKey
  have entries : extension.residentFrame.entries =
      [.storage (Inputs.InvCtx outer width).canonicalFreshKey .workspace .bit,
        .storage key .workspace (.unsignedWord width),
        .storage outer.canonicalFreshKey .workspace (.unsignedWord width)] := rfl
  let ref : CStorageRef extension.residentFrame (.unsignedWord width) :=
    ⟨key, .workspace, by rw [entries]; exact .there .here⟩
  refine ⟨.storage ref, ?_⟩
  change CInputRef.storage _ = CInputRef.storage _
  apply congrArg CInputRef.storage
  exact CStorageRef.storageRef_eq_of_key _ _ rfl

/-- Every subsequent second stage sees the same paid inverse and original modulus. -/
lemma second_stage_reads (modulus : CInputRef caller (.unsignedWord (width + 2)))
    (position : Fin ell) (environment : model.Environment) :
    let outer := Ctx caller noQuantum m ell (width + 1)
    let modulusRead := Stream.input caller noQuantum m ell (width + 1) modulus
    let extension := Inputs.extension (ctx := outer) (width := width + 1)
    let outputs := secondCell caller noQuantum m ell (width + 1)
    let inverse := inverseRead caller noQuantum m ell (width + 1)
    let chosen := Stage.actualIn caller noQuantum m ell (width + 1) extension true outputs
      inverse (Inputs.input modulusRead) position environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome,
      let returned := (chosen.2.2.record original outcome).1.1
      returned.read inverse = original.1.read inverse ∧
        returned.read (Inputs.input modulusRead) = original.1.read (Inputs.input modulusRead) := by
  dsimp only
  intro original outcome
  let outputs := secondCell caller noQuantum m ell (width + 1)
  let inverse := inverseRead caller noQuantum m ell (width + 1)
  let modulusRead := Stream.input caller noQuantum m ell (width + 1) modulus
  obtain ⟨inverseRef, inverseEq⟩ := inverse_frame_input caller noQuantum m ell (width + 1)
  have free : (outputs position).key ∉ modulusRead.storageKeys :=
    MeasurementCells.reference_not_mem_liftInput 2 _ _ _
  constructor
  · have retained := Stage.stage_frame_read_in caller noQuantum m ell width true
      outputs inverse (Inputs.input modulusRead) position environment inverseRef original outcome
    simpa only [inverseEq] using retained
  · exact Stage.stage_outer_read_in caller noQuantum m ell width true
      outputs inverse (Inputs.input modulusRead) position environment modulusRead free
        original outcome

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
