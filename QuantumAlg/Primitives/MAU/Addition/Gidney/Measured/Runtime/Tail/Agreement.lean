/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Tail.Execution
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax.Append

/-!
# Actual runtime tail agrees with the original chronological native word

The tail has no new physical measurement. Its original instruction outcomes
are the deterministic unit entries, while its actual execution path records
the real source and retained phase-cell reads. The full Store and reference
operator agree with the original repair word at that same Store. No coherent
inverse of a measured instrument is used.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Tail

noncomputable section

open Execution EncodedBit

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- The proof-side original phase list has the same increasing finite order as the actual loop. -/
def phaseInstructions (layout : Layout encoding width) :
    (count : Nat) → (Fin count → Fin (width - 2)) →
      List (Instruction encoding (width - 2))
  | 0, _ => []
  | count + 1, indices => .phase (layout.dirty (indices 0)) (indices 0) ::
      phaseInstructions layout count (fun index => indices index.succ)

private lemma phaseInstructions_eq (layout : Layout encoding width) :
    ∀ (count : Nat) (indices : Fin count → Fin (width - 2)),
      phaseInstructions layout count indices =
        List.ofFn (fun index =>
          Instruction.phase (layout.dirty (indices index)) (indices index)) := by
  intro count
  induction count with
  | zero => intro indices; rfl
  | succ count ih =>
      intro indices
      rw [phaseInstructions, List.ofFn_succ, ih]

/-- The actual phase instructions make no physical measurement and have unit physical outcomes. -/
def phaseOutcomes (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) :
    (count : Nat) → (indices : Fin count → Fin (width - 2)) →
      Instruction.WordOutcomes physical sameWires (phaseInstructions layout count indices)
  | 0, _ => ()
  | count + 1, indices =>
      ((), phaseOutcomes layout physical sameWires count (fun index => indices index.succ))

/-- Reading the retained phase cells preserves the complete caller Store. -/
lemma phaseOutcomes_store (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (store : Store ctx) :
    ∀ (count : Nat) (indices : Fin count → Fin (width - 2)),
      (Instruction.wordActualRecord (oracles := oracles) (operations := operations)
        (services := services) physical sameWires output (phaseInstructions layout count indices)
          store (phaseOutcomes layout physical sameWires count indices)).1 = store := by
  intro count
  induction count with
  | zero => intro indices; rfl
  | succ count ih => intro indices; exact ih (fun index => indices index.succ)

private lemma tensor_identity (Reference : Register) :
    (UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register)
      (1 : UnitaryOperator Reference) : HilbertOperator (Register.prod ctx.register Reference)) =
        1 := by
  rw [unitaryOperator_prodTensor_identity]
  exact Matrix.one_kronecker_one

private lemma tensor_sequence (Reference : Register)
    (second first : UnitaryOperator ctx.register) :
    (UnitaryOperator.prodTensor second (1 : UnitaryOperator Reference) :
        HilbertOperator (Register.prod ctx.register Reference)) *
      UnitaryOperator.prodTensor first (1 : UnitaryOperator Reference) =
        UnitaryOperator.prodTensor (second * first) (1 : UnitaryOperator Reference) := by
  rw [unitaryOperator_prodTensor_identity, unitaryOperator_prodTensor_identity,
    unitaryOperator_prodTensor_identity, HilbertOperator.kronecker_identity_mul]
  rfl

/-- The original deterministic outcomes have exactly the actual selected phase product. -/
lemma phaseOutcomes_kraus (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : oracles.Interpretation) (Reference : Register) (store : Store ctx) :
    ∀ (count : Nat) (indices : Fin count → Fin (width - 2)),
      Instruction.wordActualKraus (operations := operations) (services := services)
        physical sameWires output environment Reference (phaseInstructions layout count indices)
          store (phaseOutcomes layout physical sameWires count indices) =
        UnitaryOperator.prodTensor
          ((phaseRangeNative layout physical sameWires output count indices store).matrix
            environment)
          (1 : UnitaryOperator Reference) := by
  intro count
  induction count with
  | zero =>
      intro indices
      exact (tensor_identity Reference).symm
  | succ count ih =>
      intro indices
      change Instruction.wordActualKraus (operations := operations) (services := services)
        physical sameWires output environment Reference
        (phaseInstructions layout count (fun index => indices index.succ)) store
        (phaseOutcomes layout physical sameWires count (fun index => indices index.succ)) *
        (UnitaryOperator.prodTensor
          ((phaseNative layout physical sameWires output (indices 0) store).matrix environment)
          (1 : UnitaryOperator Reference)) = _
      rw [ih, tensor_sequence]
      rfl

/-- The original tail, parenthesized at the same actual loop and native-call boundaries. -/
def originalWord (layout : Layout encoding width) (constant : BitVec width) :
    List (Instruction encoding (width - 2)) :=
  .native layout.complementGates ::
    (phaseInstructions layout (width - 2) id ++
      .native (layout.carryLayout.gates (constant.setWidth (width - 2))) ::
        (phaseInstructions layout (width - 2) id ++ [.native layout.complementGates]))

/-- This comparison uses exactly the old original repair word, with no extra instruction. -/
lemma originalWord_eq (layout : Layout encoding width) (constant : BitVec width) :
    originalWord layout constant = layout.tailWord constant := by
  simp only [originalWord, phaseInstructions_eq, Layout.phaseWord, Layout.tailWord,
    List.cons_append, List.nil_append, List.append_assoc, id_eq]

/-- The old tail has only deterministic physical outcome entries; real finite reads are paths. -/
def originalOutcomes (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (constant : BitVec width) :
    Instruction.WordOutcomes physical sameWires (originalWord layout constant) :=
  ((), Instruction.appendOutcomes physical sameWires
    (phaseInstructions layout (width - 2) id)
    (.native (layout.carryLayout.gates (constant.setWidth (width - 2))) ::
      (phaseInstructions layout (width - 2) id ++ [.native layout.complementGates]))
    (phaseOutcomes layout physical sameWires (width - 2) id)
    ((), Instruction.appendOutcomes physical sameWires
      (phaseInstructions layout (width - 2) id) [.native layout.complementGates]
      (phaseOutcomes layout physical sameWires (width - 2) id) ((), ())))

/-- The original tail and actual runtime tail preserve the identical complete Store. -/
lemma originalOutcomes_store (layout : Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (constant : BitVec width) (store : Store ctx) :
    (Instruction.wordActualRecord (oracles := oracles) (operations := operations)
      (services := services) physical sameWires output (originalWord layout constant) store
        (originalOutcomes layout physical sameWires constant)).1 = store := by
  let phases := phaseInstructions layout (width - 2) id
  let measured := phaseOutcomes layout physical sameWires (width - 2) id
  let last : List (Instruction encoding (width - 2)) := [.native layout.complementGates]
  let remaining : List (Instruction encoding (width - 2)) :=
    .native (layout.carryLayout.gates (constant.setWidth (width - 2))) :: (phases ++ last)
  have finish := Instruction.wordActualRecord_append_store (oracles := oracles)
    (operations := operations) (services := services) physical sameWires output
      phases last store measured ((), ())
  have first := Instruction.wordActualRecord_append_store (oracles := oracles)
    (operations := operations) (services := services) physical sameWires output
      phases remaining store measured ((),
        Instruction.appendOutcomes physical sameWires phases last measured ((), ()))
  refine first.trans ?_
  rw [phaseOutcomes_store]
  exact finish.trans (by rw [phaseOutcomes_store]; rfl)

/-- The actual selected tail operator is the original one at the same real source/record reads. -/
lemma originalOutcomes_kraus (layout : Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : oracles.Interpretation) (Reference : Register) (store : Store ctx) :
    Instruction.wordActualKraus (operations := operations) (services := services)
      physical sameWires output environment Reference
        (originalWord layout (storedWord source store))
        store (originalOutcomes layout physical sameWires (storedWord source store)) =
      UnitaryOperator.prodTensor
        ((selectedNative layout physical sameWires source output store).matrix environment)
        (1 : UnitaryOperator Reference) := by
  let phases := phaseInstructions layout (width - 2) id
  let measured := phaseOutcomes layout physical sameWires (width - 2) id
  let last : List (Instruction encoding (width - 2)) := [.native layout.complementGates]
  let remaining : List (Instruction encoding (width - 2)) :=
    .native (layout.carryLayout.gates ((storedWord source store).setWidth (width - 2))) ::
      (phases ++ last)
  have finish := Instruction.wordActualKraus_append (operations := operations)
    (services := services) physical sameWires output environment Reference
      phases last store measured ((), ())
  have first := Instruction.wordActualKraus_append (operations := operations)
    (services := services) physical sameWires output environment Reference
      phases remaining store measured ((),
        Instruction.appendOutcomes physical sameWires phases last measured ((), ()))
  simp only [phases, measured, phaseOutcomes_store, phaseOutcomes_kraus] at first finish
  let complement : HilbertOperator (ctx.register.prod Reference) :=
    UnitaryOperator.prodTensor
      ((native physical sameWires layout.complementGates).matrix environment)
      (1 : UnitaryOperator Reference)
  let carry : HilbertOperator (ctx.register.prod Reference) :=
    UnitaryOperator.prodTensor
      ((native physical sameWires
        (layout.carryLayout.gates ((storedWord source store).setWidth (width - 2)))).matrix
        environment) (1 : UnitaryOperator Reference)
  let phase : HilbertOperator (ctx.register.prod Reference) :=
    UnitaryOperator.prodTensor
      ((phaseRangeNative layout physical sameWires output (width - 2) id store).matrix environment)
      (1 : UnitaryOperator Reference)
  refine (congrArg (fun matrix => matrix * complement) first).trans ?_
  refine (congrArg (fun matrix => ((matrix * carry) * phase) * complement) finish).trans ?_
  simp only [last, Instruction.wordActualKraus, Instruction.actualKraus, one_mul,
    complement, carry, phase, tensor_sequence]
  rfl

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Tail
