/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Execution
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope.Resources
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Reduction.Resources.General
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax.Resources.Pool
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax.Resources.Time
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Reduction.Resources.Measurements
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Algorithm.ExecutionState.Map.Support

/-!
# Paid full-capacity gates and all stored runtime-dispatch syntax

Both flag Toffolis are real events. Their original-word bounds fit the
parity-independent measured-row allowances. Static size counts both stored
modulus arms, actual low-word copying, each workspace node and each embed.
These syntax bounds are independent closed expressions in public capacity.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity

noncomputable section

open Execution ClassicalWorkspace EncodedBit Instruction

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}

/-- The two real flag gates fit inside the original parity-independent row Toffoli allowance. -/
lemma capacity_dyadic_toffoli_bound (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (constant : BitVec width) :
    wordToffoliCount (Dyadic.originalWord layout wide constant) ≤
      if width = 2 then 13 else 14 * width - 19 := by
  have actual := Measured.Layout.adderWord_toffoli_bound_general layout.adderLayout wide constant
  simp only [Dyadic.originalWord, wordToffoliCount_append]
  change 1 + wordToffoliCount (layout.adderLayout.adderWord wide constant) + 1 ≤ _
  by_cases two : width = 2
  · rw [ite_eq_left two] at actual ⊢
    omega
  · rw [ite_eq_right two] at actual ⊢
    omega

/-- Neither paid flag Toffoli adds CNOT events to the same original measured word. -/
lemma capacity_dyadic_cnot_bound (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (constant : BitVec width) :
    wordCnotCount (Dyadic.originalWord layout wide constant) ≤
      if width = 2 then 30 else 54 * width - 90 := by
  have actual := Measured.Layout.adderWord_cnot_bound_general layout.adderLayout wide constant
  simp only [Dyadic.originalWord, wordCnotCount_append]
  change 0 + wordCnotCount (layout.adderLayout.adderWord wide constant) + 0 ≤ _
  by_cases two : width = 2
  · rw [ite_eq_left two] at actual ⊢
    omega
  · rw [ite_eq_right two] at actual ⊢
    omega

/-- The actual measured word also stays within the original paid single-qubit allowance. -/
lemma capacity_dyadic_single_bound (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (constant : BitVec width) :
    wordSingleQubitBound (Dyadic.originalWord layout wide constant) ≤ 12 * width - 16 := by
  simp only [Dyadic.originalWord, wordSingleQubitBound_append,
    Measured.Layout.adderWord_single_bound]
  change 0 + (6 * width - 8) + 0 ≤ _
  omega

/-- Both actual Toffolis and the complete stored adder syntax are charged. -/
lemma capacity_dyadic_code_size (layout : Measured.Reduction.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    (Dyadic.code (oracles := oracles) (operations := BitWord.model) (services := services)
      layout physical sameWires offset output).size ≤ 140 * width + 29 := by
  have middle := Adder.code_size (oracles := oracles) (operations := BitWord.model)
    (services := services) layout.adderLayout physical sameWires offset output
  change 1 + 5 + (1 + (Adder.code (oracles := oracles) (operations := BitWord.model)
    (services := services) layout.adderLayout physical sameWires offset output).size + 5) ≤ _
  omega

/-- Full-capacity size includes the exact measurement-cell allocator and identity embedding. -/
lemma capacity_dyadic_program_size (layout : Measured.Reduction.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width)) :
    (dyadicProgram (oracles := oracles) (services := services)
      layout physical sameWires offset).size ≤ 140 * width + (width - 2) + 30 := by
  unfold dyadicProgram withCellsWithQuantumWires
  have bound := Scope.allocation_size_le
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (Transport.id ctx) rfl (dyadicShapes width) (140 * width + 30)
    (dyadicContinuation layout physical sameWires offset) (by
      intro inner cells distinct transport fresh same extension
      have child := capacity_dyadic_code_size (oracles := oracles) (services := services)
        layout physical (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (transport.liftInput offset) (RecordBank.ofWorkspace cells distinct).output
      change 1 + (dyadicBody (oracles := oracles) (services := services)
        layout physical sameWires offset cells distinct transport same).size ≤ _
      change (dyadicBody (oracles := oracles) (services := services)
        layout physical sameWires offset cells distinct transport same).size ≤ _ at child
      omega)
  simpa only [dyadicShapes, List.length_ofFn, Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using bound

/-- The strict arm charges its paid resize, extra fresh modulus word and complete row scope. -/
lemma capacity_strict_program_size (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width)) :
    (strictProgram (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset).size ≤
        372 * width + 92 * (width - 1) + (width - 2) + 117 := by
  unfold strictProgram withCellsWithQuantumWires
  have bound := Scope.allocation_size_le
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (Transport.id ctx) rfl [.unsignedWord width]
    (372 * width + 92 * (width - 1) + (width - 2) + 116)
    (strictContinuation layout wide physical sameWires modulus offset) (by
      intro inner cells distinct transport fresh same extension
      have child := Scope.program_size (oracles := oracles) (services := services)
        layout wide physical (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset)
      change 1 + 2 + (Scope.program (oracles := oracles) (services := services)
        layout wide physical (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset)).size ≤ _
      omega)
  exact bound.trans (by simp only [List.length_cons, List.length_nil]; omega)

/-- Every public capacity counts both stored modulus arms, also when one arm is unselected. -/
lemma capacity_program_size (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width)) :
    (program (oracles := oracles) (services := services)
      physical sameWires layout modulus offset).size ≤
        512 * width + 92 * (width - 1) + 2 * (width - 2) + 148 := by
  cases width with
  | zero => change 1 ≤ 148; omega
  | succ width =>
      have full := capacity_dyadic_program_size (oracles := oracles) (services := services)
        layout physical sameWires offset
      by_cases one : width + 1 = 1
      · simp only [program, dite_eq_left one, Circuit.size]
        omega
      · have strict := capacity_strict_program_size (oracles := oracles) (services := services)
          layout (by omega) physical sameWires modulus offset
        simp only [program, dite_eq_right one, Circuit.size]
        omega

/-- Every syntactic full-capacity path pays both flag gates and the complete selected adder arm. -/
lemma capacity_dyadic_code_allPath_count (layout : Measured.Reduction.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (path : (Dyadic.code (oracles := oracles) (operations := BitWord.model) (services := services)
      layout physical sameWires offset output).Path) :
    ((Dyadic.code layout physical sameWires offset output).eventTrace path).length ≤
      26 * width + 2 := by
  by_cases zero : width = 0
  · subst width
    change 2 ≤ 2
    omega
  · by_cases one : width = 1
    · subst width
      have empty : output = Fin.elim0 := funext (fun index => Fin.elim0 index)
      subst output
      exact (Dyadic.One.capacity_one_code_allPath_eventCount layout physical sameWires
        offset path).trans (by decide)
    · have wide : 2 ≤ width := by omega
      revert path
      rw [Dyadic.capacity_dyadic_code_wide layout wide]
      intro path
      have middle := Scope.adder_count (oracles := oracles) (services := services)
        layout.adderLayout wide physical sameWires offset output path.2.1
      change List.length (_ ++ (_ ++ _)) ≤ _
      simp only [List.length_append]
      change 1 + (((Adder.wideCode (oracles := oracles) (operations := BitWord.model)
        (services := services) layout.adderLayout wide physical sameWires offset output).eventTrace
        path.2.1).length + 1) ≤ _
      omega

/-- Real allocation adds no gate event, while every unselected physical path remains bounded. -/
lemma capacity_dyadic_program_allPath_count (layout : Measured.Reduction.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (path : (dyadicProgram (oracles := oracles) (services := services)
      layout physical sameWires offset).Path) :
    ((dyadicProgram layout physical sameWires offset).eventTrace path).length ≤
      26 * width + 2 := by
  unfold dyadicProgram withCellsWithQuantumWires at path ⊢
  have bound := withCellsWithQuantumWiresFrom_property
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (Transport.id ctx) rfl (dyadicShapes width)
    (dyadicContinuation layout physical sameWires offset)
    (fun _ _ code => ∀ selected, (code.eventTrace selected).length ≤ 26 * width + 2)
    (by
      intro inner transport same key shape fresh code available selected
      simpa only [Circuit.eventTrace] using available selected) (by
      intro inner cells distinct transport fresh same extension selected
      dsimp only [dyadicContinuation, dyadicBody, Circuit.eventTrace] at selected ⊢
      exact capacity_dyadic_code_allPath_count layout physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (transport.liftInput offset) (RecordBank.ofWorkspace cells distinct).output selected)
  exact bound path

/-- Every strict-capacity path pays one extra actual modulus copy before the full row envelope. -/
lemma capacity_strict_program_allPath_count (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (path : (strictProgram (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset).Path) :
    ((strictProgram layout wide physical sameWires modulus offset).eventTrace path).length ≤
      88 * width + 11 := by
  unfold strictProgram withCellsWithQuantumWires at path ⊢
  have bound := withCellsWithQuantumWiresFrom_property
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (Transport.id ctx) rfl [.unsignedWord width]
    (strictContinuation layout wide physical sameWires modulus offset)
    (fun _ _ code => ∀ selected, (code.eventTrace selected).length ≤ 88 * width + 11)
    (by
      intro inner transport same key shape fresh code available selected
      simpa only [Circuit.eventTrace] using available selected) (by
      intro inner cells distinct transport fresh same extension selected
      have row := Scope.program_allPath_eventCount (oracles := oracles) (services := services)
        layout wide physical (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset) selected.2
      change List.length (_ ++ _) ≤ _
      rw [List.length_append]
      change 1 + _ ≤ _
      omega)
  exact bound path

/-- The whole runtime dispatcher bounds all paths, including zero-operator mismatched arms. -/
lemma capacity_program_allPath_count (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout modulus offset).Path) :
    ((program physical sameWires layout modulus offset).eventTrace path).length ≤
      88 * width + 11 := by
  revert path
  cases width with
  | zero => intro path; change 0 ≤ 11; omega
  | succ width =>
      rw [capacity_program_successor (oracles := oracles) (services := services)
        physical sameWires layout modulus offset]
      by_cases one : width + 1 = 1
      · rw [dite_eq_left one]
        intro path
        cases path with
        | inl path =>
            exact (capacity_dyadic_program_allPath_count layout physical sameWires
              offset path).trans (by omega)
        | inr path => exact Nat.zero_le _
      · rw [dite_eq_right one]
        intro path
        cases path with
        | inl path =>
            exact (capacity_dyadic_program_allPath_count layout physical sameWires
              offset path).trans (by omega)
        | inr path =>
            exact capacity_strict_program_allPath_count layout (by omega) physical sameWires
              modulus offset path

/-- The same all-path envelope bounds actual quantum depth without deleting zero Kraus arms. -/
lemma capacity_program_allPath_quantumDepth (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout modulus offset).Path) :
    (program physical sameWires layout modulus offset).depth
      Resource.Event.quantumDuration path ≤ 88 * width + 11 := by
  let code := program (oracles := oracles) (services := services)
    physical sameWires layout modulus offset
  have weighted := Circuit.depth_le_weightedCount_of_pool_le code (fun _ => 1) _ path le_rfl
  have counted : code.depth (fun _ => 1) path ≤ (code.eventTrace path).length := by
    simpa [Circuit.resourcePool, ResourcePool.weightedCount_ofList] using weighted
  exact (DepthExpr.depthEval_mono Resource.Event.quantumDuration_le_one _).trans
    (counted.trans (capacity_program_allPath_count physical sameWires layout modulus offset path))


/-- The actual finite record cells occupy precisely the original adder's outcome-bit count. -/
lemma capacity_dyadic_shapes_space (width : Nat) :
    ((dyadicShapes width).map (SpacePool.ofShape (kind := .quantum))).sum =
      SpacePool.ofShape (.bits (width - 2)) := by
  ext axis
  cases axis with
  | classicalBits =>
      have two : Nat.clog 2 2 = 1 := by decide
      simp [dyadicShapes, List.ofFn_const, SpacePool.ofShape, CShape.bitWidth, two]
  | quantumSystems dimension =>
      simp [dyadicShapes, List.ofFn_const, SpacePool.ofShape]

private lemma bits_add (first second : Nat) :
    (SpacePool.ofShape (.bits first) : SpacePool .quantum) + SpacePool.ofShape (.bits second) =
      SpacePool.ofShape (.bits (first + second)) := by
  ext axis
  cases axis <;> rfl

private lemma bits_le {first second : Nat} (bound : first ≤ second) :
    (SpacePool.ofShape (.bits first) : SpacePool .quantum) ≤ SpacePool.ofShape (.bits second) := by
  intro axis
  cases axis with
  | classicalBits => exact bound
  | quantumSystems dimension => exact Nat.zero_le _

/-- The actual resident peak includes the full measurement bank and the original quantum context. -/
lemma capacity_dyadic_program_resident_le (layout : Measured.Reduction.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (path : (dyadicProgram (oracles := oracles) (services := services)
      layout physical sameWires offset).Path) :
    (dyadicProgram layout physical sameWires offset).peakResidentSpace path ≤
      SpacePool.ofShape (.bits (width - 2)) + ctx.residentSpace := by
  unfold dyadicProgram withCellsWithQuantumWires at path ⊢
  have bound := withCellsWithQuantumWiresFrom_resident_le
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (Transport.id ctx) rfl (dyadicShapes width)
    (dyadicContinuation layout physical sameWires offset) 0 (by
      intro inner cells distinct transport fresh same extension selected
      dsimp only [dyadicContinuation] at selected ⊢
      rw [Circuit.peakResidentSpace_embed, zero_add]) path
  rw [capacity_dyadic_shapes_space] at bound
  simpa only [add_zero] using bound

/-- The strict resident peak pays the copied modulus in addition to every real row scratch cell. -/
lemma capacity_strict_program_resident_le (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (path : (strictProgram (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset).Path) :
    (strictProgram layout wide physical sameWires modulus offset).peakResidentSpace path ≤
      SpacePool.ofShape (.bits (3 * width + 1 + (width - 2))) + ctx.residentSpace := by
  unfold strictProgram withCellsWithQuantumWires at path ⊢
  have bound := withCellsWithQuantumWiresFrom_resident_le
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (Transport.id ctx) rfl [.unsignedWord width]
    (strictContinuation layout wide physical sameWires modulus offset)
    (SpacePool.ofShape (.bits (2 * width + 1 + (width - 2)))) (by
      intro inner cells distinct transport fresh same extension selected
      dsimp only [strictContinuation] at selected ⊢
      rw [Circuit.peakResidentSpace_seq, Circuit.peakResidentSpace_embed]
      apply SpacePool.max_le
      · intro axis
        change inner.residentSpace axis ≤ _ + inner.residentSpace axis
        omega
      · exact Scope.program_resident_le layout wide physical
          (sameWires.trans (quantumLayout_wires_of_quantumWires same))
          (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset) selected.2) path
  have shapes : ([CShape.unsignedWord width].map
      (SpacePool.ofShape (kind := .quantum))).sum = SpacePool.ofShape (.bits width) := by
    ext axis
    cases axis <;> simp [SpacePool.ofShape, CShape.bitWidth]
  rw [shapes, bits_add] at bound
  have arithmetic : width + (2 * width + 1 + (width - 2)) =
      3 * width + 1 + (width - 2) := by omega
  simpa only [arithmetic] using bound

/-- Every actual arm keeps the original quantum bank and pays all resident classical cells. -/
lemma capacity_program_resident_le (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout modulus offset).Path) :
    (program physical sameWires layout modulus offset).peakResidentSpace path ≤
      SpacePool.ofShape (.bits (3 * width + 1 + (width - 2))) + ctx.residentSpace := by
  revert path
  cases width with
  | zero =>
      rw [capacity_program_zero]
      intro path
      rw [Circuit.peakResidentSpace_id]
      intro axis
      change ctx.residentSpace axis ≤ _ + ctx.residentSpace axis
      omega
  | succ width =>
      have full (selected) :=
        capacity_dyadic_program_resident_le (oracles := oracles) (services := services)
          layout physical sameWires offset selected
      have enlarged : SpacePool.ofShape (.bits (width + 1 - 2)) + ctx.residentSpace ≤
          SpacePool.ofShape (.bits (3 * (width + 1) + 1 + (width + 1 - 2))) +
            ctx.residentSpace := by
        intro axis
        exact Nat.add_le_add_right ((bits_le
          (first := width + 1 - 2)
          (second := 3 * (width + 1) + 1 + (width + 1 - 2)) (by omega)) axis) _
      rw [capacity_program_successor (oracles := oracles) (services := services)
        physical sameWires layout modulus offset]
      by_cases one : width + 1 = 1
      · rw [dite_eq_left one]
        intro path
        cases path with
        | inl path => exact (full path).trans enlarged
        | inr path =>
            change (Circuit.id (model := .quantum AlgorithmGate.model oracles BitWord.model
              services) ctx).peakResidentSpace path ≤ _
            rw [Circuit.peakResidentSpace_id]
            intro axis
            change ctx.residentSpace axis ≤ _ + ctx.residentSpace axis
            omega
      · rw [dite_eq_right one]
        intro path
        cases path with
        | inl path => exact (full path).trans enlarged
        | inr path =>
            exact capacity_strict_program_resident_le layout (by omega) physical sameWires
              modulus offset path

/-- The actual auxiliary peak includes the full record bank and original quantum context. -/
lemma capacity_dyadic_program_auxiliary_le (layout : Measured.Reduction.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (path : (dyadicProgram (oracles := oracles) (services := services)
      layout physical sameWires offset).Path) :
    (dyadicProgram layout physical sameWires offset).peakAuxiliarySpace path ≤
      SpacePool.ofShape (.bits (width - 2)) + ctx.auxiliarySpace := by
  unfold dyadicProgram withCellsWithQuantumWires at path ⊢
  have bound := withCellsWithQuantumWiresFrom_auxiliary_le
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (Transport.id ctx) rfl (dyadicShapes width)
    (dyadicContinuation layout physical sameWires offset) 0 (by
      intro inner cells distinct transport fresh same extension selected
      dsimp only [dyadicContinuation] at selected ⊢
      rw [Circuit.peakAuxiliarySpace_embed, zero_add]) path
  rw [capacity_dyadic_shapes_space] at bound
  simpa only [add_zero] using bound

/-- The strict auxiliary peak pays the copied modulus in addition to every real row scratch cell. -/
lemma capacity_strict_program_auxiliary_le (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (path : (strictProgram (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset).Path) :
    (strictProgram layout wide physical sameWires modulus offset).peakAuxiliarySpace path ≤
      SpacePool.ofShape (.bits (3 * width + 1 + (width - 2))) + ctx.auxiliarySpace := by
  unfold strictProgram withCellsWithQuantumWires at path ⊢
  have bound := withCellsWithQuantumWiresFrom_auxiliary_le
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (Transport.id ctx) rfl [.unsignedWord width]
    (strictContinuation layout wide physical sameWires modulus offset)
    (SpacePool.ofShape (.bits (2 * width + 1 + (width - 2)))) (by
      intro inner cells distinct transport fresh same extension selected
      dsimp only [strictContinuation] at selected ⊢
      rw [Circuit.peakAuxiliarySpace_seq, Circuit.peakAuxiliarySpace_embed]
      apply SpacePool.max_le
      · intro axis
        change inner.auxiliarySpace axis ≤ _ + inner.auxiliarySpace axis
        omega
      · exact Scope.program_auxiliary_le layout wide physical
          (sameWires.trans (quantumLayout_wires_of_quantumWires same))
          (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset) selected.2) path
  have shapes : ([CShape.unsignedWord width].map
      (SpacePool.ofShape (kind := .quantum))).sum = SpacePool.ofShape (.bits width) := by
    ext axis
    cases axis <;> simp [SpacePool.ofShape, CShape.bitWidth]
  rw [shapes, bits_add] at bound
  have arithmetic : width + (2 * width + 1 + (width - 2)) =
      3 * width + 1 + (width - 2) := by omega
  simpa only [arithmetic] using bound

/-- Every actual arm keeps the original quantum bank and pays all auxiliary classical cells. -/
lemma capacity_program_auxiliary_le (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (path : (program (oracles := oracles) (services := services)
      physical sameWires layout modulus offset).Path) :
    (program physical sameWires layout modulus offset).peakAuxiliarySpace path ≤
      SpacePool.ofShape (.bits (3 * width + 1 + (width - 2))) + ctx.auxiliarySpace := by
  revert path
  cases width with
  | zero =>
      rw [capacity_program_zero]
      intro path
      rw [Circuit.peakAuxiliarySpace_id]
      intro axis
      change ctx.auxiliarySpace axis ≤ _ + ctx.auxiliarySpace axis
      omega
  | succ width =>
      have full (selected) :=
        capacity_dyadic_program_auxiliary_le (oracles := oracles) (services := services)
          layout physical sameWires offset selected
      have enlarged : SpacePool.ofShape (.bits (width + 1 - 2)) + ctx.auxiliarySpace ≤
          SpacePool.ofShape (.bits (3 * (width + 1) + 1 + (width + 1 - 2))) +
            ctx.auxiliarySpace := by
        intro axis
        exact Nat.add_le_add_right ((bits_le
          (first := width + 1 - 2)
          (second := 3 * (width + 1) + 1 + (width + 1 - 2)) (by omega)) axis) _
      rw [capacity_program_successor (oracles := oracles) (services := services)
        physical sameWires layout modulus offset]
      by_cases one : width + 1 = 1
      · rw [dite_eq_left one]
        intro path
        cases path with
        | inl path => exact (full path).trans enlarged
        | inr path =>
            change (Circuit.id (model := .quantum AlgorithmGate.model oracles BitWord.model
              services) ctx).peakAuxiliarySpace path ≤ _
            rw [Circuit.peakAuxiliarySpace_id]
            intro axis
            change ctx.auxiliarySpace axis ≤ _ + ctx.auxiliarySpace axis
            omega
      · rw [dite_eq_right one]
        intro path
        cases path with
        | inl path => exact (full path).trans enlarged
        | inr path =>
            exact capacity_strict_program_auxiliary_le layout (by omega) physical sameWires
              modulus offset path

private lemma capacity_word_resources_transport (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (first second : List (Instruction encoding (width - 2))) (same : first = second)
    (store : Store ctx) (outcomes : WordOutcomes physical sameWires first) :
    let before := wordActualRecord (oracles := oracles) (operations := BitWord.model)
      (services := services) physical sameWires output first store outcomes
    let after := wordActualRecord (oracles := oracles) (operations := BitWord.model)
      (services := services) physical sameWires output second store
        (Eq.mp (congrArg (WordOutcomes physical sameWires) same) outcomes)
    (wordCircuit physical sameWires output first).eventTrace before.2 =
        (wordCircuit physical sameWires output second).eventTrace after.2 ∧
      ∀ duration, (wordCircuit physical sameWires output first).depth duration before.2 =
        (wordCircuit physical sameWires output second).depth duration after.2 := by
  cases same
  exact ⟨rfl, fun _ => rfl⟩

private def capacity_bracket_outcomes (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (gates : List (GateSpec encoding)) (word : List (Instruction encoding (width - 2)))
    (outcomes : WordOutcomes physical sameWires word) :
    WordOutcomes physical sameWires ([.native gates] ++ word ++ [.native gates]) :=
  appendOutcomes physical sameWires ([.native gates] ++ word) [.native gates]
    (appendOutcomes physical sameWires [.native gates] word ((), ()) outcomes) ((), ())

private lemma capacity_bracket_resources (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (gates : List (GateSpec encoding)) (word : List (Instruction encoding (width - 2)))
    (store : Store ctx) (outcomes : WordOutcomes physical sameWires word) :
    let middle := wordActualRecord (oracles := oracles) (operations := BitWord.model)
      (services := services) physical sameWires output word store outcomes
    let whole := wordActualRecord (oracles := oracles) (operations := BitWord.model)
      (services := services) physical sameWires output ([.native gates] ++ word ++ [.native gates])
      store (capacity_bracket_outcomes physical sameWires gates word outcomes)
    let flip := Circuit.unitary (allowAllocation := false)
      (operations := BitWord.model) (classicalOracles := services)
      (native (oracles := oracles) physical sameWires gates)
    (wordCircuit physical sameWires output ([.native gates] ++ word ++ [.native gates])).eventTrace
        whole.2 = flip.eventTrace () ++ (wordCircuit physical sameWires output word).eventTrace
          middle.2 ++ flip.eventTrace () ∧
      ∀ duration,
        (wordCircuit physical sameWires output ([.native gates] ++ word ++ [.native gates])).depth
          duration whole.2 = flip.depth duration () +
            (wordCircuit physical sameWires output word).depth duration middle.2 +
              flip.depth duration () := by
  have first := Adder.original_append_resources (width := width) (oracles := oracles)
    (operations := BitWord.model) (services := services) physical sameWires output
    word outcomes [.native gates] store ((), ())
  have last := Adder.original_append_resources (width := width) (oracles := oracles)
    (operations := BitWord.model) (services := services) physical sameWires output
    [.native gates] ((), ()) ([.native gates] ++ word) store
    (appendOutcomes physical sameWires [.native gates] word ((), ()) outcomes)
  dsimp only at first last ⊢
  constructor
  · have traced := last.1
    rw [first.1] at traced
    simpa only [capacity_bracket_outcomes, wordCircuit, wordActualRecord, actualRecord,
      Instruction.circuit, native, Circuit.eventTrace, List.append_nil] using traced
  · intro duration
    have timed := last.2 duration
    rw [first.2 duration] at timed
    simpa only [capacity_bracket_outcomes, wordCircuit, wordActualRecord, actualRecord,
      Instruction.circuit, native, Circuit.depth, Circuit.eventDepth, DepthExpr.depthEval,
      Nat.add_zero] using timed

/-- The real wider dyadic tuple has the same complete event word and arbitrary-duration depth. -/
lemma capacity_dyadic_wide_resources (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : ∀ index, (output index).key ∉ offset.storageKeys) (store : Store ctx)
    (outcomes : Dyadic.WideOutcomes layout physical sameWires) :
    let code := Dyadic.wideCode (oracles := oracles) (services := services)
      layout wide physical sameWires offset output
    let record := Dyadic.wideRecord layout wide physical sameWires offset output store outcomes
    let original := Dyadic.originalWord layout wide (storedWord offset store)
    let old := wordActualRecord (oracles := oracles) (operations := BitWord.model)
      (services := services) physical sameWires output original store
      (Dyadic.originalWideOutcomes layout wide physical sameWires
        (storedWord offset store) outcomes)
    code.eventTrace record.2 = (wordCircuit physical sameWires output original).eventTrace old.2 ∧
      ∀ duration, code.depth duration record.2 =
        (wordCircuit physical sameWires output original).depth duration old.2 := by
  have current := Adder.wideCode_resources_agree (oracles := oracles)
    (operations := BitWord.model) (services := services) layout.adderLayout wide physical
    sameWires offset output separate store outcomes.2.1
  have transported := capacity_word_resources_transport (oracles := oracles) (services := services)
    physical sameWires output
    (Adder.originalWord layout.adderLayout wide (storedWord offset store))
    (layout.adderLayout.adderWord wide (storedWord offset store))
    (Adder.originalWord_eq layout.adderLayout wide (storedWord offset store)) store
    (Adder.originalOutcomes layout.adderLayout wide physical sameWires
      (storedWord offset store) outcomes.2.1)
  have bracket := capacity_bracket_resources (oracles := oracles) (services := services)
    physical sameWires output layout.toggleFlagGates
    (layout.adderLayout.adderWord wide (storedWord offset store)) store
    (Eq.mp (congrArg (WordOutcomes physical sameWires)
      (Adder.originalWord_eq layout.adderLayout wide (storedWord offset store)))
      (Adder.originalOutcomes layout.adderLayout wide physical sameWires
        (storedWord offset store) outcomes.2.1))
  dsimp only at current transported bracket ⊢
  constructor
  · have middle := current.1.trans transported.1
    have whole := bracket.1
    rw [← middle] at whole
    simpa only [Dyadic.wideCode, Dyadic.wideRecord, Dyadic.originalWord,
      Dyadic.originalWideOutcomes, capacity_bracket_outcomes, Dyadic.toggle, Circuit.eventTrace,
      List.append_assoc] using whole.symm
  · intro duration
    have middle := (current.2 duration).trans (transported.2 duration)
    have whole := bracket.2 duration
    rw [← middle] at whole
    simpa only [Dyadic.wideCode, Dyadic.wideRecord, Dyadic.originalWord,
      Dyadic.originalWideOutcomes, capacity_bracket_outcomes, Dyadic.toggle, Circuit.depth,
      Circuit.eventDepth, DepthExpr.depthEval, Nat.add_assoc] using whole.symm

/-- Full-capacity resources refer to the same actual native record and both paid flag gates. -/
def DyadicResources : {width : Nat} → Measured.Reduction.Layout encoding width →
    QubitLayout encoding.width → BitVec width →
    List (Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services)) → Nat → Prop
  | 0, _, _, _, events, time =>
      Reduction.quantumEvents events = [.gate .toffoli, .gate .toffoli] ∧ time = 2
  | 1, _, _, offset, events, time =>
      Reduction.quantumEvents events = [.gate .toffoli] ++
        (if offset.getLsbD 0 then [.gate .cnot] else []) ++ [.gate .toffoli] ∧
        time = 2 + (if offset.getLsbD 0 then 1 else 0)
  | width + 2, layout, physical, offset, events, time =>
      ∃ (inner : RuntimeCtx .quantum)
        (same : physical.toQuantum.wires = inner.quantumLayout.wires)
        (output : Fin width → CWriteRef inner (.finite 2)) (store : Store inner)
        (outcomes : WordOutcomes physical same (Dyadic.originalWord layout (by omega) offset)),
        let code := wordCircuit (oracles := oracles) (operations := BitWord.model)
          (services := services) physical same output (Dyadic.originalWord layout (by omega) offset)
        let original := wordActualRecord (oracles := oracles) (operations := BitWord.model)
          (services := services) physical same output (Dyadic.originalWord layout (by omega) offset)
          store outcomes
        Reduction.quantumEvents events = Reduction.quantumEvents (code.eventTrace original.2) ∧
          time = code.depth Resource.Event.quantumDuration original.2

/-- Actual inner dyadic records consume the same original event and quantum-depth witness. -/
lemma capacity_dyadic_inner_resources (layout : Measured.Reduction.Layout encoding width)
    (positive : 0 < width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width)) (bank : RecordBank ctx (width - 2))
    (separate : ∀ index, (bank.output index).key ∉ offset.storageKeys)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx true :=
      Circuit.embed (ContextEmbedding.identity ctx)
      (Dyadic.code (oracles := oracles) (operations := BitWord.model) (services := services)
        layout physical sameWires offset bank.output)
    let chosen := dyadicInnerActual layout positive physical sameWires offset bank.output
      separate environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, DyadicResources layout physical (storedWord offset original.1)
      (code.eventTrace (chosen.2.2.record original outcome).2)
      (code.depth Resource.Event.quantumDuration (chosen.2.2.record original outcome).2) := by
  dsimp only
  cases width with
  | zero => omega
  | succ width =>
      cases width with
      | zero =>
          intro original outcome
          change Reduction.quantumEvents
            ((Dyadic.One.code (oracles := oracles) (operations := BitWord.model)
              (services := services) layout physical sameWires offset).eventTrace
                (Dyadic.One.record layout physical sameWires offset original.1).2) = _ ∧ _
          constructor
          · rw [Dyadic.One.capacity_one_code_selected_trace]
            cases (storedWord offset original.1).getLsbD 0 <;> rfl
          · have timed := Dyadic.One.capacity_one_code_selected_depth
              (oracles := oracles) (operations := BitWord.model) (services := services)
              layout physical sameWires offset original.1 Resource.Event.quantumDuration
            change (Dyadic.One.code (oracles := oracles) (operations := BitWord.model)
              (services := services) layout physical sameWires offset).depth
                Resource.Event.quantumDuration
                (Dyadic.One.record layout physical sameWires offset original.1).2 =
              2 + (if (storedWord offset original.1).getLsbD 0 then 1 else 0)
            rw [timed]
            simp only [Resource.Event.quantumDuration_gate]
            omega
      | succ width =>
          dsimp only [dyadicInnerActual, Execution.RecordedInstrument.pack,
            Execution.Instrument.recorded, Execution.Instrument.embedIdentity,
            Dyadic.wideInstrument]
          intro original outcome
          have resource := capacity_dyadic_wide_resources (oracles := oracles)
            (services := services) layout (by omega) physical sameWires offset bank.output
            separate original.1 outcome
          refine ⟨ctx, sameWires, bank.output, original.1,
            Dyadic.originalWideOutcomes layout (by omega) physical sameWires
              (storedWord offset original.1) outcome, ?_, ?_⟩
          · exact congrArg Reduction.quantumEvents resource.1
          · exact resource.2 Resource.Event.quantumDuration

/-- The real allocator preserves that exact fine-resource witness at the original offset read. -/
lemma capacity_dyadic_resources (layout : Measured.Reduction.Layout encoding width)
    (positive : 0 < width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (before : Store ctx) :
    let code := dyadicProgram layout physical sameWires offset
    let chosen := dyadicActual layout positive physical sameWires offset environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, DyadicResources layout physical (storedWord offset before)
      (code.eventTrace (chosen.2.2.record (before, hidden) outcome).2)
      (code.depth Resource.Event.quantumDuration
        (chosen.2.2.record (before, hidden) outcome).2) := by
  let property := fun {inner : RuntimeCtx .quantum} (transport : Transport ctx inner)
    (_same : ctx.quantumWires = inner.quantumWires)
    (code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) inner inner true)
    (chosen : Execution.RecordedInstrument.Packed code environment) =>
      letI : Fintype chosen.1 := chosen.2.1
      ∀ original outcome, transport.ReadsAs before original.1 →
        DyadicResources layout physical (storedWord offset before)
          (code.eventTrace (chosen.2.2.record original outcome).2)
          (code.depth Resource.Event.quantumDuration (chosen.2.2.record original outcome).2)
  have allocated : property (Transport.id ctx) rfl
      (dyadicProgram layout physical sameWires offset)
      (dyadicActual layout positive physical sameWires offset environment) := by
    unfold dyadicProgram dyadicActual recordedWithCells
      withCellsWithQuantumWires
    apply Scope.recorded_property property
    · intro inner transport same key shape fresh code chosen child original outcome reads
      exact child (original.1.pushWorkspace key shape fresh, original.2) outcome
        (transport.workspaceTransport_readsAs_pushWorkspace key shape fresh reads)
    · intro inner cells distinct transport fresh same extension original outcome reads
      have offsetRead : storedWord (transport.liftInput offset) original.1 =
          storedWord offset before := by unfold storedWord; rw [reads offset]
      have resource := capacity_dyadic_inner_resources layout positive physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (transport.liftInput offset) (RecordBank.ofWorkspace cells distinct)
        (capacity_dyadic_bank_avoids cells distinct transport fresh offset)
        environment original outcome
      simpa only [dyadicContinuation, dyadicBody, offsetRead] using resource
  dsimp only
  intro hidden outcome
  exact allocated (before, hidden) outcome (Transport.workspaceTransport_readsAs_id before)

/-- The actual modulus resize pays one classical operation and has zero quantum duration. -/
lemma capacity_copy_resources (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (ClassicalRoutines.CounterDispatch.Native.leaf
      (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (allowAllocation := false) (copyLowOp modulus output)).Path) :
    let code := ClassicalRoutines.CounterDispatch.Native.leaf
      (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (allowAllocation := false) (copyLowOp modulus output)
    Reduction.quantumEvents (code.eventTrace path) = [] ∧
      code.depth Resource.Event.quantumDuration path = 0 ∧
      Reduction.classicalOperations (code.eventTrace path) = 1 := by
  exact ⟨rfl, rfl, rfl⟩

/-- The strict arm keeps the original quantum record after its paid actual modulus copy. -/
lemma capacity_strict_resources (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (before : Store ctx) :
    let code := strictProgram layout wide physical sameWires modulus offset
    let chosen := strictActual layout wide physical sameWires modulus offset environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (before, hidden) outcome = 0 ∨
      Scope.OriginalResources layout wide physical
        (BitVec.ofNat width (storedWord modulus before).toNat) (storedWord offset before)
        (code.eventTrace (chosen.2.2.record (before, hidden) outcome).2)
        (code.depth Resource.Event.quantumDuration
          (chosen.2.2.record (before, hidden) outcome).2) := by
  let property := fun {inner : RuntimeCtx .quantum} (transport : Transport ctx inner)
    (_same : ctx.quantumWires = inner.quantumWires)
    (code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) inner inner true)
    (chosen : Execution.RecordedInstrument.Packed code environment) =>
      letI : Fintype chosen.1 := chosen.2.1
      ∀ original outcome, transport.ReadsAs before original.1 →
        chosen.2.2.operator original outcome = 0 ∨
          Scope.OriginalResources layout wide physical
            (BitVec.ofNat width (storedWord modulus before).toNat) (storedWord offset before)
            (code.eventTrace (chosen.2.2.record original outcome).2)
            (code.depth Resource.Event.quantumDuration (chosen.2.2.record original outcome).2)
  have allocated : property (Transport.id ctx) rfl
      (strictProgram layout wide physical sameWires modulus offset)
      (strictActual layout wide physical sameWires modulus offset environment) := by
    unfold strictProgram strictActual recordedWithCells withCellsWithQuantumWires
    apply Scope.recorded_property property
    · intro inner transport same key shape fresh code chosen child original outcome reads
      exact child (original.1.pushWorkspace key shape fresh, original.2) outcome
        (transport.workspaceTransport_readsAs_pushWorkspace key shape fresh reads)
    · intro inner cells distinct transport fresh same extension original outcome reads
      let copied := original.1.applyOp (copyLowOp (transport.liftInput modulus) cells.head.ref)
      let row := Scope.actual layout wide physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset) environment
      let code := strictContinuation (oracles := oracles) (services := services)
        layout wide physical sameWires modulus offset cells distinct transport fresh same extension
      let entry := strictInnerActual layout wide physical sameWires modulus offset environment
        cells distinct transport fresh same extension
      let : Fintype row.1 := row.2.1
      let : Fintype entry.1 := entry.2.1
      have modulusRead : storedWord (.storage cells.head.ref.toCStorageRef) copied =
          BitVec.ofNat width (storedWord modulus before).toNat := by
        rw [capacity_copyLow_word]
        unfold storedWord
        rw [reads modulus]
      have safe : cells.head.ref.key ∉ (transport.liftInput offset).storageKeys := by
        cases cells with
        | cons first rest => exact fresh.1 offset
      have offsetRead : storedWord (transport.liftInput offset) copied =
          storedWord offset before := by
        unfold storedWord
        rw [capacity_copyLow_read _ _ _ _ safe, reads offset]
      have operatorEq : entry.2.2.operator original outcome =
          row.2.2.operator (copied, original.2) outcome.2 := by
        change _ * 1 = _
        exact mul_one _
      have eventEq : Reduction.quantumEvents
          (code.eventTrace (entry.2.2.record original outcome).2) =
            Reduction.quantumEvents
              ((Scope.program layout wide physical
                (sameWires.trans (quantumLayout_wires_of_quantumWires same))
                (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset)).eventTrace
                (row.2.2.record (copied, original.2) outcome.2).2) := by
        rfl
      have timeEq : code.depth Resource.Event.quantumDuration
          (entry.2.2.record original outcome).2 =
            (Scope.program layout wide physical
              (sameWires.trans (quantumLayout_wires_of_quantumWires same))
              (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset)).depth
              Resource.Event.quantumDuration
              (row.2.2.record (copied, original.2) outcome.2).2 := by
        change 0 + _ = _
        exact Nat.zero_add _
      have resource := Scope.actual_quantumResources layout wide physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset)
        environment copied original.2 outcome.2
      rw [modulusRead, offsetRead] at resource
      rcases resource with zero |
        ⟨originalCtx, originalSame, output, stored, measured, trace, depth⟩
      · exact Or.inl (operatorEq.trans zero)
      · exact Or.inr ⟨originalCtx, originalSame, output, stored, measured,
          eventEq.trans trace, timeEq.trans depth⟩
  dsimp only
  intro hidden outcome
  exact allocated (before, hidden) outcome (Transport.workspaceTransport_readsAs_id before)

/-- The actual modulus selects an original resource witness, with literal small-width identity. -/
def CapacityResources : {width : Nat} → Frame encoding width → QubitLayout encoding.width →
    Nat → BitVec width →
    List (Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services)) → Nat → Prop
  | 0, _, _, _, _, events, time => Reduction.quantumEvents events = [] ∧ time = 0
  | 1, layout, physical, modulus, offset, events, time =>
      if modulus = 2 then DyadicResources layout physical offset events time
      else Reduction.quantumEvents events = [] ∧ time = 0
  | width + 2, layout, physical, modulus, offset, events, time =>
      if modulus = 2 ^ (width + 2) then DyadicResources layout physical offset events time
      else Scope.OriginalResources layout (by omega) physical
        (BitVec.ofNat (width + 2) modulus) offset events time

/-- The full actual dispatcher connects its retained path to the same original quantum resources.
Wrong retained branch tags have zero operator. Their separate all-Path charges are not removed.
-/
lemma capacity_actual_resources (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (before : Store ctx)
    (fitted : (storedWord modulus before).toNat ≤ 2 ^ width) :
    let code := program physical sameWires layout modulus offset
    let chosen := actual physical sameWires environment layout modulus offset
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (before, hidden) outcome = 0 ∨
      CapacityResources layout physical (storedWord modulus before).toNat
        (storedWord offset before) (code.eventTrace (chosen.2.2.record (before, hidden) outcome).2)
        (code.depth Resource.Event.quantumDuration
          (chosen.2.2.record (before, hidden) outcome).2) := by
  dsimp only
  cases width with
  | zero =>
      intro hidden outcome
      exact Or.inr ⟨rfl, rfl⟩
  | succ width =>
      cases width with
      | zero =>
          dsimp only [actual, conditionalPacked, RecordedInstrument.pack, conditionalInstrument]
          intro hidden outcome
          have read := capacity_high_read modulus before fitted
          by_cases full : (storedWord modulus before).toNat = 2
          · have selected : (before.read (highInput modulus)).toBool = true := by
              simpa only [Nat.pow_one, full, decide_true] using read
            cases outcome with
            | inl outcome =>
                simp only [selected, ite_true]
                right
                have resource := capacity_dyadic_resources layout (by decide) physical sameWires
                  offset environment before hidden outcome
                simpa only [CapacityResources, ite_eq_left full, program, selectedRecord,
                  Circuit.eventTrace, Circuit.depth, Circuit.eventDepth] using resource
            | inr outcome => exact Or.inl (by simp only [selected, ite_true])
          · have selected : (before.read (highInput modulus)).toBool = false := by
              simpa only [Nat.pow_one, full, decide_false] using read
            cases outcome with
            | inl outcome => exact Or.inl (by simp only [selected, Bool.false_eq_true, ite_false])
            | inr outcome =>
                simp only [selected, Bool.false_eq_true, ite_false]
                right
                simp only [CapacityResources, ite_eq_right full]
                exact ⟨rfl, rfl⟩
      | succ width =>
          dsimp only [actual, conditionalPacked, RecordedInstrument.pack, conditionalInstrument]
          intro hidden outcome
          have read := capacity_high_read modulus before fitted
          by_cases full : (storedWord modulus before).toNat = 2 ^ (width + 2)
          · have selected : (before.read (highInput modulus)).toBool = true := by
              simpa only [full, decide_true] using read
            cases outcome with
            | inl outcome =>
                simp only [selected, ite_true]
                right
                have resource := capacity_dyadic_resources layout (by omega) physical sameWires
                  offset environment before hidden outcome
                simpa only [CapacityResources, ite_eq_left full, program, selectedRecord,
                  Circuit.eventTrace, Circuit.depth, Circuit.eventDepth] using resource
            | inr outcome => exact Or.inl (by simp only [selected, ite_true])
          · have selected : (before.read (highInput modulus)).toBool = false := by
              simpa only [full, decide_false] using read
            cases outcome with
            | inl outcome => exact Or.inl (by simp only [selected, Bool.false_eq_true, ite_false])
            | inr outcome =>
                simp only [selected, Bool.false_eq_true, ite_false]
                have resource := capacity_strict_resources layout (by omega) physical sameWires
                  modulus offset environment before hidden outcome
                simp only [CapacityResources, ite_eq_right full, program, selectedRecord,
                  Circuit.eventTrace, Circuit.depth, Circuit.eventDepth]
                split_ifs with one
                · omega
                · exact resource

private lemma capacity_filter_pool_le {model : ExecutionModel}
    (predicate : Resource.Event model → Bool) (events : List (Resource.Event model)) :
    ResourcePool.ofList (events.filter predicate) ≤ ResourcePool.ofList events := by
  apply ResourcePool.le_iff_count.mpr
  intro focus
  simp only [ResourcePool.count_ofList]
  induction events with
  | nil => simp only [List.filter_nil, List.count_nil, le_refl]
  | cons event events ih =>
      by_cases same : event = focus <;> cases kept : predicate event <;>
        simp_all
      omega

private lemma capacity_quantum_pool_le {model : ExecutionModel}
    (events : List (Resource.Event model)) :
    ResourcePool.ofList (Reduction.quantumEvents events) ≤ ResourcePool.ofList events := by
  unfold Reduction.quantumEvents
  exact capacity_filter_pool_le _ events

/-- Independent original native allowances, including every physical measurement and quantum time.
-/
def FineResources (width : Nat)
    (events : List (Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services)))
    (time : Nat) : Prop :=
  ResourcePool.ofList (Reduction.quantumEvents events) ≤
    coordinatePool oracles BitWord.model services
      (if width = 0 then 0 else if width = 1 then 2 else if width = 2 then 13 else 14 * width - 19)
      (if width ≤ 1 then width else if width = 2 then 30 else 54 * width - 90)
      (12 * width - 16) (2 * (width - 2)) ∧
    time ≤
      (if width = 0 then 0 else if width = 1 then 2 else
        if width = 2 then 13 else 14 * width - 19) +
      (if width ≤ 1 then width else if width = 2 then 30 else 54 * width - 90) +
      (12 * width - 16)

private lemma capacity_word_fine {records : Nat} (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin records → CWriteRef ctx (.finite 2))
    (word : List (Instruction encoding records))
    (path : (wordCircuit (oracles := oracles) (operations := BitWord.model)
      (services := services) physical sameWires output word).Path)
    (toffoli : wordToffoliCount word ≤ if width = 2 then 13 else 14 * width - 19)
    (cnot : wordCnotCount word ≤ if width = 2 then 30 else 54 * width - 90)
    (single : wordSingleQubitBound word ≤ 12 * width - 16)
    (measured : wordMeasurementCount word ≤ 2 * (width - 2)) :
    FineResources width
      ((wordCircuit physical sameWires output word).eventTrace path)
      ((wordCircuit physical sameWires output word).depth Resource.Event.quantumDuration path) := by
  have nonzero : width ≠ 0 := by omega
  have notOne : width ≠ 1 := by omega
  have more : ¬width ≤ 1 := by omega
  have pool := wordCircuit_pool_bound (oracles := oracles) (operations := BitWord.model)
    (services := services) physical sameWires output word path
  have time := wordCircuit_quantumTime_bound (oracles := oracles) (operations := BitWord.model)
    (services := services) physical sameWires output word path
  have filter := capacity_quantum_pool_le
    ((wordCircuit (oracles := oracles) (operations := BitWord.model) (services := services)
      physical sameWires output word).eventTrace path)
  refine ⟨?_, ?_⟩
  · simp only [nonzero, notOne, more, ite_false]
    exact filter.trans (pool.trans (coordinatePool_mono toffoli cnot single measured))
  · simp only [nonzero, notOne, more, ite_false]
    exact time.trans (Nat.add_le_add (Nat.add_le_add toffoli cnot) single)

/-- The actual strict-row witness satisfies the original parity-independent fine coordinates. -/
lemma capacity_strict_fine (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width) (modulus offset : BitVec width)
    (events : List (Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services)))
    (time : Nat)
    (actual : Scope.OriginalResources layout wide physical modulus offset events time) :
    FineResources width events time := by
  obtain ⟨inner, same, output, store, outcomes, trace, depth⟩ := actual
  have toffoli := Measured.Reduction.Layout.modularWord_toffoli_bound_general
    layout wide modulus offset
  have coordinates := Measured.Reduction.Layout.modularWord_coordinate_bounds_general
    layout wide modulus offset
  have measured : wordMeasurementCount (layout.modularWord wide modulus offset) ≤
      2 * (width - 2) := by
    rw [Measured.Reduction.Layout.modularWord_measurementCount]
    split <;> omega
  have bounded := capacity_word_fine wide physical same output
    (layout.modularWord wide modulus offset)
    (wordActualRecord (oracles := oracles) (operations := BitWord.model) (services := services)
      physical same output (layout.modularWord wide modulus offset) store outcomes).2
    toffoli coordinates.1 coordinates.2 measured
  unfold FineResources at bounded ⊢
  rw [trace, depth]
  exact bounded

/-- The real full-capacity word fits the same original fine allowances, including both Toffolis.
-/
lemma capacity_dyadic_fine (layout : Measured.Reduction.Layout encoding width)
    (positive : 0 < width) (physical : QubitLayout encoding.width) (offset : BitVec width)
    (events : List (Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services)))
    (time : Nat) (actual : DyadicResources layout physical offset events time) :
    FineResources width events time := by
  cases width with
  | zero => omega
  | succ width =>
      cases width with
      | zero =>
          obtain ⟨trace, depth⟩ := actual
          unfold FineResources
          rw [trace, depth]
          constructor
          · apply ResourcePool.le_iff_count.mpr
            intro focus
            cases offset.getLsbD 0 <;>
              simp [coordinatePool, ResourcePool.count_add, ResourcePool.count_singleton] <;>
              split_ifs <;> omega
          · cases offset.getLsbD 0 <;> decide
      | succ width =>
          obtain ⟨inner, same, output, store, outcomes, trace, depth⟩ := actual
          have measured : wordMeasurementCount (Dyadic.originalWord layout (by omega) offset) ≤
              2 * (width + 1 + 1 - 2) := by
            rw [wordMeasurementCount_eq_ventIndices_length]
            simp only [Dyadic.originalWord, ventIndices_append, ventIndices,
              Measured.Layout.adderWord_ventIndices, List.nil_append, List.append_nil,
              List.length_ofFn]
            omega
          have bounded := capacity_word_fine (by omega : 2 ≤ width + 1 + 1)
            physical same output (Dyadic.originalWord layout (by omega) offset)
            (wordActualRecord (oracles := oracles) (operations := BitWord.model)
              (services := services) physical same output
              (Dyadic.originalWord layout (by omega) offset) store outcomes).2
            (capacity_dyadic_toffoli_bound layout (by omega) offset)
            (capacity_dyadic_cnot_bound layout (by omega) offset)
            (capacity_dyadic_single_bound layout (by omega) offset) measured
          unfold FineResources at bounded ⊢
          rw [trace, depth]
          exact bounded

/-- Every selected full-domain resource witness has the independent original native budget. -/
lemma capacity_resources_fine (layout : Frame encoding width)
    (physical : QubitLayout encoding.width) (modulus : Nat) (offset : BitVec width)
    (events : List (Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services)))
    (time : Nat) (actual : CapacityResources layout physical modulus offset events time) :
    FineResources width events time := by
  cases width with
  | zero =>
      obtain ⟨trace, depth⟩ := actual
      unfold FineResources
      rw [trace, depth]
      simp [coordinatePool]
  | succ width =>
      cases width with
      | zero =>
          by_cases full : modulus = 2
          · simp only [CapacityResources, ite_eq_left full] at actual
            exact capacity_dyadic_fine layout (by decide) physical offset events time actual
          · simp only [CapacityResources, ite_eq_right full] at actual
            obtain ⟨trace, depth⟩ := actual
            unfold FineResources
            rw [trace, depth]
            simp [coordinatePool]
      | succ width =>
          by_cases full : modulus = 2 ^ (width + 2)
          · simp only [CapacityResources, ite_eq_left full] at actual
            exact capacity_dyadic_fine layout (by omega) physical offset events time actual
          · simp only [CapacityResources, ite_eq_right full] at actual
            exact capacity_strict_fine layout (by omega) physical _ offset events time actual

/-- The same actual nonzero branch record satisfies every independent native coordinate and time.
This conclusion retains zero operators for impossible tags; all-Path bounds remain separate.
-/
lemma capacity_actual_fine (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (before : Store ctx)
    (fitted : (storedWord modulus before).toNat ≤ 2 ^ width) :
    let code := program physical sameWires layout modulus offset
    let chosen := actual physical sameWires environment layout modulus offset
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (before, hidden) outcome = 0 ∨
      FineResources width (code.eventTrace (chosen.2.2.record (before, hidden) outcome).2)
        (code.depth Resource.Event.quantumDuration
          (chosen.2.2.record (before, hidden) outcome).2) := by
  dsimp only
  intro hidden outcome
  have resource := capacity_actual_resources physical sameWires layout modulus offset
    environment before fitted hidden outcome
  exact resource.imp id (capacity_resources_fine layout physical _ _ _ _)

/-- Every retained strict-arm path pays the actual extra copy and at most nine row operations.
The bound includes zero-operator retained tags and is an event count, not arbitrary-duration time.
-/
lemma capacity_strict_classicalOperations (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let code := strictProgram layout wide physical sameWires modulus offset
    let chosen := strictActual layout wide physical sameWires modulus offset environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome,
      Reduction.classicalOperations
        (code.eventTrace (chosen.2.2.record original outcome).2) ≤ 10 := by
  let property := fun {inner : RuntimeCtx .quantum} (_ : Transport ctx inner)
    (_ : ctx.quantumWires = inner.quantumWires)
    (code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) inner inner true)
    (chosen : RecordedInstrument.Packed code environment) =>
      letI : Fintype chosen.1 := chosen.2.1
      ∀ original outcome,
        Reduction.classicalOperations (code.eventTrace (chosen.2.2.record original outcome).2) ≤ 10
  unfold strictProgram strictActual recordedWithCells withCellsWithQuantumWires
  apply Scope.recorded_property property
  · intro inner transport same key shape fresh code chosen child original outcome
    exact child (original.1.pushWorkspace key shape fresh, original.2) outcome
  · intro inner cells distinct transport fresh same extension original outcome
    let copied := original.1.applyOp (copyLowOp (transport.liftInput modulus) cells.head.ref)
    let row := Scope.actual layout wide physical
      (sameWires.trans (quantumLayout_wires_of_quantumWires same))
      (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset) environment
    let : Fintype row.1 := row.2.1
    have counted := Scope.actual_classicalOperations layout wide physical
      (sameWires.trans (quantumLayout_wires_of_quantumWires same))
      (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset)
      environment (copied, original.2) outcome.2
    change 1 + Reduction.classicalOperations
      ((Scope.program layout wide physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset)).eventTrace
        (row.2.2.record (copied, original.2) outcome.2).2) ≤ 10
    dsimp only [row]
    omega

private lemma capacity_supported_record
    {code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx true}
    {Outcome : Type} [Fintype Outcome]
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (instrument : RecordedInstrument code Outcome environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState × (History × code.Path)))
    (positive : 0 < ((code.execute environment Reference state).block result).mass) :
    ∃ (original : Store ctx × (services.HiddenState × History)) (outcome : Outcome),
      0 < (state.block original).mass ∧
        instrument.operator (original.1, original.2.1) outcome ≠ 0 ∧
        sourceFullRetainedRecord instrument.record original outcome = result := by
  have nonzero : ((code.execute environment Reference state).block result).matrix ≠ 0 := by
    intro empty
    have mass : ((code.execute environment Reference state).block result).mass = 0 := by
      simp only [DensityOperator.mass, empty, Matrix.trace_zero, Complex.zero_re]
    exact (ne_of_gt positive) mass
  rw [instrument.blocks Reference state result] at nonzero
  obtain ⟨original, _, first⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
  obtain ⟨outcome, _, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero first
  have same : sourceFullRetainedRecord instrument.record original outcome = result := by
    by_contra absent
    exact term (ite_eq_right absent)
  rw [ite_eq_left same] at term
  have inputPositive : 0 < (state.block original).mass := by
    by_contra absent
    have mass : (state.block original).mass = 0 :=
      le_antisymm (le_of_not_gt absent) (state.block original).mass_nonneg
    have empty := state.block_eq_zero_of_mass_eq_zero original mass
    exact term (by rw [empty, DensityOperator.zero_matrix, mul_zero, zero_mul])
  refine ⟨original, outcome, inputPositive, ?_, same⟩
  intro empty
  exact term (by rw [empty, Scope.lift_zero, zero_mul, zero_mul])

/-- Positive complete output blocks have the same fine budget under the original fitted input read.
The proof derives a nonzero actual Kraus record; no branch or action certificate is required.
-/
lemma capacity_supported_block_fine (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (fitted : ∀ original, 0 < (state.block original).mass →
      (storedWord modulus original.1).toNat ≤ 2 ^ width)
    (result : Store ctx × (services.HiddenState × (History ×
      (program (oracles := oracles) (services := services)
        physical sameWires layout modulus offset).Path)))
    (positive : 0 < (((program physical sameWires layout modulus offset).execute
      environment Reference state).block result).mass) :
    FineResources width
      ((program physical sameWires layout modulus offset).eventTrace result.2.2.2)
      ((program physical sameWires layout modulus offset).depth
        Resource.Event.quantumDuration result.2.2.2) := by
  let chosen := actual physical sameWires environment layout modulus offset
  let : Fintype chosen.1 := chosen.2.1
  obtain ⟨original, outcome, inputPositive, nonzero, same⟩ :=
    capacity_supported_record environment chosen.2.2 Reference state result positive
  have bounded := capacity_actual_fine physical sameWires layout modulus offset
    environment original.1 (fitted original inputPositive) original.2.1 outcome
  have fine := bounded.resolve_left nonzero
  have path := congrArg (fun entry => entry.2.2.2) same
  dsimp only [sourceFullRetainedRecord] at path
  rw [← path]
  exact fine

/-- The actual AlgorithmRun support predicate entails the same independent native budget.
Only positive input blocks need the original extended-modulus representation bound.
-/
lemma capacity_run_supports_fine (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width)) {shape : CShape} (output : Output ctx shape)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register)
    (input : ExecutionState (Store ctx × services.HiddenState) (ctx.register.prod Reference))
    (fitted : ∀ original, 0 < (input.block original).mass →
      (storedWord modulus original.1).toNat ≤ 2 ^ width) :
    let run : AlgorithmRun (.quantum AlgorithmGate.model oracles BitWord.model services)
      ctx ctx shape := ⟨program physical sameWires layout modulus offset, output⟩
    ∀ path, run.Supports environment Reference input path →
      FineResources width (run.code.eventTrace path)
        (run.code.depth Resource.Event.quantumDuration path) := by
  classical
  dsimp only
  intro path supported
  let initial := input.mapClassical (fun value => (value.1, (value.2, value.1)))
  let code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx true :=
    program physical sameWires layout modulus offset
  change 0 < (((code.execute environment Reference initial).mapClassical
    (fun record => record.2.2.2)).block path).mass at supported
  obtain ⟨result, samePath, positive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff
      (code.execute environment Reference initial) (fun record => record.2.2.2) path).mp supported
  have represented : ∀ original, 0 < (initial.block original).mass →
      (storedWord modulus original.1).toNat ≤ 2 ^ width := by
    intro original positive
    obtain ⟨source, same, sourcePositive⟩ :=
      (ExecutionState.mapClassical_block_mass_pos_iff input
        (fun value => (value.1, (value.2, value.1))) original).mp positive
    have store := congrArg Prod.fst same
    rw [← store]
    exact fitted source sourcePositive
  have bounded := capacity_supported_block_fine physical sameWires layout modulus offset
    environment Reference initial represented result positive
  rw [samePath] at bounded
  exact bounded

/-- The selected full-capacity body emits only the original quantum word's events. -/
lemma capacity_dyadic_inner_classical (layout : Measured.Reduction.Layout encoding width)
    (positive : 0 < width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width)) (bank : RecordBank ctx (width - 2))
    (separate : ∀ index, (bank.output index).key ∉ offset.storageKeys)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx true :=
      Circuit.embed (ContextEmbedding.identity ctx)
        (Dyadic.code layout physical sameWires offset bank.output)
    let chosen := dyadicInnerActual layout positive physical sameWires offset bank.output
      separate environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome,
      Reduction.classicalOperations
        (code.eventTrace (chosen.2.2.record original outcome).2) = 0 := by
  dsimp only
  cases width with
  | zero => omega
  | succ width =>
      cases width with
      | zero =>
          intro original outcome
          change Reduction.classicalOperations
            ((Dyadic.One.code (oracles := oracles) (operations := BitWord.model)
              (services := services) layout physical sameWires offset).eventTrace
                (Dyadic.One.record layout physical sameWires offset original.1).2) = 0
          rw [Dyadic.One.capacity_one_code_selected_trace]
          cases (storedWord offset original.1).getLsbD 0 <;>
            simp [Reduction.classicalOperations, Resource.Event.classicalOperationWeight]
      | succ width =>
          dsimp only [dyadicInnerActual, RecordedInstrument.pack, Instrument.recorded,
            Instrument.embedIdentity, Dyadic.wideInstrument]
          intro original outcome
          have trace := (capacity_dyadic_wide_resources (oracles := oracles)
            (services := services) layout (by omega) physical sameWires offset bank.output
            separate original.1 outcome).1
          change Reduction.classicalOperations
            ((Dyadic.wideCode (oracles := oracles) (services := services)
              layout (by omega) physical sameWires offset bank.output).eventTrace
              (Dyadic.wideRecord layout (by omega) physical sameWires offset bank.output
                original.1 outcome).2) = 0
          rw [trace]
          exact Reduction.original_classicalOperations physical sameWires bank.output _ _

/-- The allocator emits no classical-operation leaf around the actual dyadic quantum record. -/
lemma capacity_dyadic_classical (layout : Measured.Reduction.Layout encoding width)
    (positive : 0 < width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let code := dyadicProgram layout physical sameWires offset
    let chosen := dyadicActual layout positive physical sameWires offset environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome,
      Reduction.classicalOperations
        (code.eventTrace (chosen.2.2.record original outcome).2) = 0 := by
  let property := fun {inner : RuntimeCtx .quantum} (_ : Transport ctx inner)
    (_ : ctx.quantumWires = inner.quantumWires)
    (code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) inner inner true)
    (chosen : RecordedInstrument.Packed code environment) =>
      letI : Fintype chosen.1 := chosen.2.1
      ∀ original outcome,
        Reduction.classicalOperations (code.eventTrace (chosen.2.2.record original outcome).2) = 0
  unfold dyadicProgram dyadicActual recordedWithCells withCellsWithQuantumWires
  apply Scope.recorded_property property
  · intro inner transport same key shape fresh code chosen child original outcome
    exact child (original.1.pushWorkspace key shape fresh, original.2) outcome
  · intro inner cells distinct transport fresh same extension original outcome
    have counted := capacity_dyadic_inner_classical layout positive physical
      (sameWires.trans (quantumLayout_wires_of_quantumWires same))
      (transport.liftInput offset) (RecordBank.ofWorkspace cells distinct)
      (capacity_dyadic_bank_avoids cells distinct transport fresh offset)
      environment original outcome
    simpa only [dyadicContinuation, dyadicBody] using counted

/-- Every actual full-domain record pays at most ten classical operations, including the new copy.
This includes impossible retained tags and preserves their separately counted syntax.
-/
lemma capacity_actual_classicalOperations (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let code := program physical sameWires layout modulus offset
    let chosen := actual physical sameWires environment layout modulus offset
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome,
      Reduction.classicalOperations
        (code.eventTrace (chosen.2.2.record original outcome).2) ≤ 10 := by
  dsimp only
  cases width with
  | zero => intros; exact (by decide : 0 ≤ 10)
  | succ width =>
      cases width with
      | zero =>
          dsimp only [actual, conditionalPacked, RecordedInstrument.pack, conditionalInstrument]
          intro original outcome
          cases outcome with
          | inl outcome =>
              have zero := capacity_dyadic_classical layout (by decide) physical sameWires
                offset environment original outcome
              simpa only [program, selectedRecord, Circuit.eventTrace, zero] using
                (show (0 : Nat) ≤ 10 by decide)
          | inr outcome => exact (by decide : 0 ≤ 10)
      | succ width =>
          dsimp only [actual, conditionalPacked, RecordedInstrument.pack, conditionalInstrument]
          intro original outcome
          cases outcome with
          | inl outcome =>
              have zero := capacity_dyadic_classical layout (by omega) physical sameWires
                offset environment original outcome
              simpa only [program, selectedRecord, Circuit.eventTrace, zero] using
                (show (0 : Nat) ≤ 10 by decide)
          | inr outcome =>
              have bounded := capacity_strict_classicalOperations layout (by omega) physical
                sameWires modulus offset environment original outcome
              simp only [program, selectedRecord, Circuit.eventTrace]
              split_ifs with one
              · omega
              · exact bounded

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity
