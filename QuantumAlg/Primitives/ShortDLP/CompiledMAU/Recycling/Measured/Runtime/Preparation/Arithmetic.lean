/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Reference
import all QuantumAlg.Core.Algorithm.ExecutionState.Unitary
import all QuantumAlg.Core.Base.Gate.BasisAction
import all QuantumAlg.Core.Execution.Basis.Seeded.Processing
import all QuantumAlg.Core.Execution.Basis.Seeded.Unitary
import all QuantumAlg.Core.Execution.Classical.Workspace.Prefix
import all QuantumAlg.Core.Execution.Classical.Workspace.Prefix.Embedding
import all QuantumAlg.Core.Execution.Classical.Workspace.Record.Unitary
import all QuantumAlg.Core.Execution.Context.Embedding.Union
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Context.Permutation.References
import all QuantumAlg.Core.Execution.Context.Relabeling.References
import all QuantumAlg.Core.Execution.Context.Union.References
import all QuantumAlg.Core.Execution.Instrument.WorkspacePrefix
import all QuantumAlg.Core.Execution.Measurement.Cells.Frame
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Execution
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax.Storage.Finite
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Execution
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Record
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Construction
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation.Observation
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation.Seed
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.EncodedPower
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Execution
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Program
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Execution
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Execution
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Record
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Stage.Components
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Stage.Tail

/-! # Actual runtime preparation arithmetic -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation
noncomputable section
open scoped BigOperators
open Execution ClassicalWorkspace
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open NormalizedVector EncodedBit.MeasuredUncompute
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Exponentiation.Gidney.Measured.Runtime
attribute [local instance] Classical.decEq

/-- The actual single source X has its complete encoded basis action at every positive width. -/
lemma seedSource_succ_action (w : Nat) (environment : Model.Environment)
    (label : Physical.Registers (w + 1)) :
    (seedSource (w + 1)).applyNormalized environment.quantum
      (NormalizedVector.ket ((Physical.qubits (w + 1)).basisEquiv.symm
        ((Physical.encoding (w + 1)).encode label))) =
      NormalizedVector.ket ((Physical.qubits (w + 1)).basisEquiv.symm
        ((Physical.encoding (w + 1)).encode
          ((EncodedBit.GateSpec.x ((Physical.layout (w + 1)).source ⟨0, by omega⟩)).step label))) :=
  (EncodedBit.GateSpec.realizes (Physical.qubits (w + 1)) .empty
    (.x ((Physical.layout (w + 1)).source ⟨0, by omega⟩))
    environment.quantum).apply_encoded_ket label

/-- A real native basis action transports the full CQ seed before the actual path is appended. -/
lemma seed_apply_native {ctx : RuntimeCtx .quantum}
    (program : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (environment : Model.Environment) (initial final : ctx.register.Index)
    (action : program.applyNormalized environment.quantum (NormalizedVector.ket initial) =
      NormalizedVector.ket final)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (Model.HiddenState × History))
    (seeded : BasisSeeded.Holds initial state) :
    BasisSeeded.Holds final (state.applyUnitary fun _ => UnitaryOperator.prodTensor
      (program.matrix environment.quantum) (1 : UnitaryOperator Reference)) := by
  have actual := BasisSeeded.unitary (allowAllocation := true)
    (operations := BitWord.model) (services := .empty)
    program environment initial final action state seeded
  let changed : State ctx Reference (Model.HiddenState × History) :=
    state.applyUnitary fun _ => UnitaryOperator.prodTensor
    (program.matrix environment.quantum) (1 : UnitaryOperator Reference)
  let update := fun entry : Model.HiddenState × History => (entry.1, (entry.2, ()))
  have transported : changed.mapHistory update =
      (Circuit.unitary (allowAllocation := true) (operations := BitWord.model)
        (classicalOracles := .empty) program).execute environment Reference state := by
    rw [Circuit.execute_unitary]
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  have moved := (congrArg (BasisSeeded.Holds final) transported).mpr actual
  exact BasisSeeded.of_mapHistory final changed update moved

/-- The real canonical one has exactly the original source least-significant port set. -/
lemma runtime_seed_true_port (width N : Nat) (wide : 0 < width) (nontrivial : 1 < N)
    (port : Port width)
    (selected : ((Physical.layout width).bit port).get (seedLabel width N) = true) :
    port = .inr (.inl ⟨0, wide⟩) := by
  rw [seedLabel, Physical.cleanLabel, Physical.label_bit, Nat.mod_eq_of_lt nontrivial] at selected
  cases port with
  | inl control => cases control; cases selected
  | inr remainder =>
      cases remainder with
      | inl index =>
          simp only [BitVec.getLsbD_ofNat, index.isLt, decide_true, Bool.true_and] at selected
          have zero : index.val = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp selected
          exact congrArg (fun source : Fin width =>
            (.inr (.inl source) : Port width)) (Fin.ext zero)
      | inr _ => cases selected

/-- Every original physical port of the actual allocated zero label is false. -/
lemma runtime_seed_zero_port (width : Nat) (port : Port width) :
    ((Physical.layout width).bit port).get (0 : Physical.Registers width) = false := by
  change (0 : Nat).testBit _ = false
  simp

/-- The selected source port reads the real canonical one at every positive width. -/
lemma runtime_seed_picked_read (w N : Nat) (nontrivial : 1 < N) :
    ((Physical.layout (w + 1)).bit (.inr (.inl ⟨0, by omega⟩))).get
      (seedLabel (w + 1) N) = true := by
  rw [seedLabel, Physical.cleanLabel, Physical.label_bit, Nat.mod_eq_of_lt nontrivial]
  simp only [BitVec.getLsbD_ofNat, Nat.zero_lt_succ, decide_true,
    Bool.true_and, Nat.testBit_zero]

/-- The actual one-gate source flip prepares one modulo every nontrivial original modulus. -/
lemma runtime_seed_source_label (w N : Nat) (nontrivial : 1 < N) :
    (EncodedBit.GateSpec.x ((Physical.layout (w + 1)).source ⟨0, by omega⟩)).step 0 =
      seedLabel (w + 1) N := by
  change ((Physical.layout (w + 1)).source ⟨0, by omega⟩).flip 0 = seedLabel (w + 1) N
  let picked : Port (w + 1) := .inr (.inl ⟨0, by omega⟩)
  have pickedRead : ((Physical.layout (w + 1)).bit picked).get (seedLabel (w + 1) N) =
      true := runtime_seed_picked_read w N nontrivial
  apply Physical.label_ext (w + 1)
  intro port
  by_cases selected : port = picked
  · subst port
    change ((Physical.layout (w + 1)).source ⟨0, by omega⟩).get
      (((Physical.layout (w + 1)).source ⟨0, by omega⟩).flip 0) =
        ((Physical.layout (w + 1)).bit picked).get (seedLabel (w + 1) N)
    rw [EncodedBit.get_flip_self]
    exact (congrArg Bool.not (runtime_seed_zero_port (w + 1) picked)).trans pickedRead.symm
  · have different : ((Physical.layout (w + 1)).source ⟨0, by omega⟩).wire ≠
        ((Physical.layout (w + 1)).bit port).wire :=
      (Physical.layout (w + 1)).wire_ne (fun same => selected same.symm)
    rw [EncodedBit.get_flip_of_wire_ne _ _ different, runtime_seed_zero_port]
    have absent : ((Physical.layout (w + 1)).bit port).get (seedLabel (w + 1) N) ≠ true :=
      fun on => selected (runtime_seed_true_port (w + 1) N (by omega) nontrivial port on)
    cases read : ((Physical.layout (w + 1)).bit port).get (seedLabel (w + 1) N) with
    | false => rfl
    | true => exact False.elim (absent read)

/-- This genuine native word supplies the full-width seed ket throughout the original domain. -/
lemma runtime_seed_source_ket (w N : Nat) (nontrivial : 1 < N)
    (environment : Model.Environment) :
    (seedSource (w + 1)).applyNormalized environment.quantum
      (NormalizedVector.ket ((Physical.qubits (w + 1)).basisEquiv.symm
        ((Physical.encoding (w + 1)).encode 0))) =
      NormalizedVector.ket ((Physical.qubits (w + 1)).basisEquiv.symm
        ((Physical.encoding (w + 1)).encode (seedLabel (w + 1) N))) := by
  have actual := seedSource_succ_action w environment 0
  exact actual.trans (congrArg (fun label : Physical.Registers (w + 1) =>
    NormalizedVector.ket ((Physical.qubits (w + 1)).basisEquiv.symm
      ((Physical.encoding (w + 1)).encode label))) (runtime_seed_source_label w N nontrivial))

/-- On actual modulus-one support, both paid writes execute and the complete quantum state stays. -/
lemma seedScopes_one_execute {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (Model.HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = 1) :
    (seedScopes width sameWires modulus).execute environment Reference state =
      state.mapClassical (fun entry => (entry.1, seedHistory width sameWires modulus entry)) := by
  let selected := fun entry : Store ctx × (Model.HiddenState × History) =>
    UnitaryOperator.prodTensor
      (if (entry.1.read modulus).toNat = 1 then (1 : UnitaryOperator ctx.register) else
        (unitaryOfEqualWires (Physical.qubits width).toQuantum ctx.quantumLayout sameWires
          (seedSource width)).matrix environment.quantum)
      (1 : UnitaryOperator Reference)
  have tensorIdentity : UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register)
      (1 : UnitaryOperator Reference) = 1 := by
    apply Subtype.ext
    rw [unitaryOperator_prodTensor_identity]
    exact Matrix.one_kronecker_one
  have substituted := ExecutionState.applyUnitary_congr_on_positive state selected (fun _ => 1)
    (by
      intro entry positive
      have condition :
          (if (entry.1.read modulus).toNat = 1 then (1 : UnitaryOperator ctx.register) else
            (unitaryOfEqualWires (Physical.qubits width).toQuantum ctx.quantumLayout sameWires
              (seedSource width)).matrix environment.quantum) = 1 :=
        ite_eq_left (supported entry positive)
      exact (congrArg (fun operator : UnitaryOperator ctx.register =>
        UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference)) condition).trans
          tensorIdentity)
  have identity : state.applyUnitary
      (fun _ => (1 : UnitaryOperator (ctx.register.prod Reference))) =
      state := by
    apply ExecutionState.ext
    intro entry
    exact DensityOperator.applyUnitary_one (state.block entry)
  have applied := substituted.trans identity
  have actual := seedScopes_execute_selected width sameWires modulus environment Reference state
  have aligned : (seedScopes width sameWires modulus).execute environment Reference state =
      (state.applyUnitary selected).mapClassical
        (fun entry => (entry.1, seedHistory width sameWires modulus entry)) :=
    actual.trans (ExecutionState.executionState_mapClassical_congr _ rfl)
  have mapped := congrArg (fun part : State ctx Reference (Model.HiddenState × History) =>
    part.mapClassical (fun entry => (entry.1, seedHistory width sameWires modulus entry))) applied
  exact aligned.trans mapped

/-- The actual N=1 loader preserves any intrinsic full-store/reference basis seed. -/
lemma seedScopes_one_seeded {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (Model.HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = 1)
    (seed : ctx.register.Index) (seeded : BasisSeeded.Holds seed state) :
    BasisSeeded.Holds seed
      ((seedScopes width sameWires modulus).execute environment Reference state) := by
  have kept : BasisSeeded.Holds seed
      (state.mapClassical (fun entry => (entry.1, seedHistory width sameWires modulus entry))) :=
    BasisSeeded.mapStore seed state seeded id (seedHistory width sameWires modulus)
  have actual := seedScopes_one_execute width sameWires modulus environment
    Reference state supported
  exact (congrArg (BasisSeeded.Holds seed) actual).mpr kept

/-- A genuine nontrivial read selects the same actual single source X on every supported block. -/
lemma seedScopes_nontrivial_execute {ctx : RuntimeCtx .quantum} (w N : Nat)
    (nontrivial : 1 < N)
    (sameWires : (Physical.qubits (w + 1)).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (w + 2))) (environment : Model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (Model.HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N) :
    (seedScopes (w + 1) sameWires modulus).execute environment Reference state =
      (state.applyUnitary fun _ => UnitaryOperator.prodTensor
        ((unitaryOfEqualWires (Physical.qubits (w + 1)).toQuantum ctx.quantumLayout sameWires
          (seedSource (w + 1))).matrix environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          (entry.1, seedNontrivialHistory (w + 1) sameWires modulus entry) := by
  let selected := fun entry : Store ctx × (Model.HiddenState × History) =>
    UnitaryOperator.prodTensor
      (if (entry.1.read modulus).toNat = 1 then (1 : UnitaryOperator ctx.register) else
        (unitaryOfEqualWires (Physical.qubits (w + 1)).toQuantum ctx.quantumLayout sameWires
          (seedSource (w + 1))).matrix environment.quantum)
      (1 : UnitaryOperator Reference)
  let native := UnitaryOperator.prodTensor
    ((unitaryOfEqualWires (Physical.qubits (w + 1)).toQuantum ctx.quantumLayout sameWires
      (seedSource (w + 1))).matrix environment.quantum) (1 : UnitaryOperator Reference)
  have substituted := ExecutionState.applyUnitary_congr_on_positive state selected (fun _ => native)
    (by
      intro entry positive
      have notOne : (entry.1.read modulus).toNat ≠ 1 := by
        have actual := supported entry positive
        omega
      have condition :
          (if (entry.1.read modulus).toNat = 1 then (1 : UnitaryOperator ctx.register) else
            (unitaryOfEqualWires (Physical.qubits (w + 1)).toQuantum ctx.quantumLayout sameWires
              (seedSource (w + 1))).matrix environment.quantum) =
          (unitaryOfEqualWires (Physical.qubits (w + 1)).toQuantum ctx.quantumLayout sameWires
            (seedSource (w + 1))).matrix environment.quantum := ite_eq_right notOne
      exact congrArg (fun operator : UnitaryOperator ctx.register =>
        UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference)) condition)
  have actual := seedScopes_execute_selected (w + 1) sameWires modulus environment Reference state
  have aligned : (seedScopes (w + 1) sameWires modulus).execute environment Reference state =
      (state.applyUnitary selected).mapClassical
        (fun entry => (entry.1, seedNontrivialHistory (w + 1) sameWires modulus entry)) :=
    actual.trans (ExecutionState.executionState_mapClassical_congr _ rfl)
  have mapped := congrArg (fun part : State ctx Reference (Model.HiddenState × History) =>
    part.mapClassical
      (fun entry => (entry.1, seedNontrivialHistory (w + 1) sameWires modulus entry))) substituted
  exact aligned.trans mapped

/-- The full CQ loader establishes the canonical physical 1%N seed for every nontrivial modulus. -/
lemma seedScopes_nontrivial_seeded {ctx : RuntimeCtx .quantum} (w N : Nat)
    (nontrivial : 1 < N)
    (sameWires : (Physical.qubits (w + 1)).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (w + 2))) (environment : Model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (Model.HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (seeded : BasisSeeded.Holds (seedBasis (w + 1) sameWires 0) state) :
    BasisSeeded.Holds (seedBasis (w + 1) sameWires (seedLabel (w + 1) N))
      ((seedScopes (w + 1) sameWires modulus).execute environment Reference state) := by
  let program := unitaryOfEqualWires (Physical.qubits (w + 1)).toQuantum
    ctx.quantumLayout sameWires (seedSource (w + 1))
  have nativeAction := UnitaryCircuit.equalWires_apply_encoded_ket_of_eq ctx.quantumLayout
    sameWires (seedSource (w + 1)) environment.quantum 0 (seedLabel (w + 1) N)
    (runtime_seed_source_ket w N nontrivial environment)
  have normalizedAction : program.applyNormalized environment.quantum
      (NormalizedVector.ket (seedBasis (w + 1) sameWires 0)) =
      NormalizedVector.ket (seedBasis (w + 1) sameWires (seedLabel (w + 1) N)) := by
    apply NormalizedVector.ext
    intro index
    exact congrArg (fun vector : HilbertVector ctx.register => vector index) nativeAction
  have moved := seed_apply_native program environment (seedBasis (w + 1) sameWires 0)
    (seedBasis (w + 1) sameWires (seedLabel (w + 1) N)) normalizedAction Reference state seeded
  let changed : State ctx Reference (Model.HiddenState × History) :=
    state.applyUnitary fun _ => UnitaryOperator.prodTensor (program.matrix environment.quantum)
      (1 : UnitaryOperator Reference)
  have kept : BasisSeeded.Holds (seedBasis (w + 1) sameWires (seedLabel (w + 1) N))
      (changed.mapClassical
        (fun entry => (entry.1, seedNontrivialHistory (w + 1) sameWires modulus entry))) :=
    BasisSeeded.mapStore _ changed moved id (seedNontrivialHistory (w + 1) sameWires modulus)
  have actual := seedScopes_nontrivial_execute w N nontrivial sameWires modulus environment
    Reference state supported
  exact (congrArg (BasisSeeded.Holds (seedBasis (w + 1) sameWires (seedLabel (w + 1) N)))
    actual).mpr kept

/-- The original modulus-one canonical identity label is the complete all-zero physical label. -/
lemma runtime_seed_one_label (width : Nat) : seedLabel width 1 = 0 := by
  apply Physical.label_ext width
  intro port
  have zero := runtime_seed_zero_port width port
  rw [seedLabel, Physical.cleanLabel, Physical.label_bit]
  cases port with
  | inl control => cases control; exact zero.symm
  | inr rest =>
    cases rest with
    | inl index =>
      have sourceZero : BitVec.ofNat width (1 % 1) = 0 := by simp
      rw [sourceZero]
      change (0 : BitVec width).getLsbD index.val =
        ((Physical.layout width).bit (.inr (.inl index))).get 0
      have blank : (0 : BitVec width).getLsbD index.val = false := by
        change (0 : Nat).testBit index.val = false
        simp
      exact blank.trans zero.symm
    | inr _ => exact zero.symm

/-- The empty arithmetic source word is zero inside its real four-qubit physical bank. -/
lemma runtime_seed_zero_width_label (N : Nat) : seedLabel 0 N = 0 := by
  apply Physical.label_ext 0
  intro port
  have zero := runtime_seed_zero_port 0 port
  rw [seedLabel, Physical.cleanLabel, Physical.label_bit]
  cases port with
  | inl control => cases control; exact zero.symm
  | inr rest =>
    cases rest with
    | inl index => exact Fin.elim0 index
    | inr _ => exact zero.symm

/-- The independent physical data label equals the original prepared carrier in the same wires. -/
lemma runtime_seed_basis_prepared (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell width N : Nat) :
    seedBasis width (context_wires caller noQuantum m ell width) (seedLabel width N) =
      preparedSeed caller noQuantum m ell width N := rfl

/-- The actual all-zero bank is the same original physical source basis data, at every width. -/
lemma runtime_seed_basis_zero (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell width : Nat) :
    seedBasis width (context_wires caller noQuantum m ell width) 0 =
      (Stage.StageCtx caller noQuantum m ell width).quantumLayout.zeroLabel :=
  ShortDLP.CompiledMAU.Recycling.Measured.placed_zero caller noQuantum m ell width

/-- The real positive-width loader transports the complete zero frame in any equal-wires context. -/
lemma seedProgram_positive_seeded {ctx : RuntimeCtx .quantum} (w N : Nat)
    (positive : 0 < N)
    (same : (Physical.qubits (w + 1)).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (w + 2))) (environment : Model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (Model.HiddenState × History))
    (source : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (initial : BasisSeeded.Holds (seedBasis (w + 1) same 0) state) :
    BasisSeeded.Holds (seedBasis (w + 1) same (seedLabel (w + 1) N))
      ((seedProgram (w + 1) same modulus).execute environment Reference state) := by
  by_cases one : N = 1
  · have actual := seedScopes_one_seeded (w + 1) same modulus environment Reference
      state (fun entry supported => (source entry supported).trans one)
      (seedBasis (w + 1) same 0) initial
    have label : seedLabel (w + 1) N = 0 := by
      simpa only [one] using runtime_seed_one_label (w + 1)
    have target := congrArg (seedBasis (w + 1) same) label
    exact (congrArg (fun basis => BasisSeeded.Holds basis
      ((seedProgram (w + 1) same modulus).execute environment Reference state))
      target).mpr actual
  · have nontrivial : 1 < N := by omega
    exact seedScopes_nontrivial_seeded w N nontrivial same modulus environment Reference
      state source initial

/-- Empty arithmetic width retains the actual bank, retained cells and identity history. -/
lemma runtimePrepare_zero_seeded (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell N : Nat)
    (modulus : CInputRef caller (.unsignedWord 1))
    (environment : Model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference (Model.HiddenState × History)) :
    BasisSeeded.Holds (preparedSeed caller noQuantum m ell 0 N)
      ((runtimePrepare caller noQuantum m ell 0 modulus).execute environment Reference state) := by
  let first := runtimeAllocate caller noQuantum m ell 0
  let allocated : State (Stage.StageCtx caller noQuantum m ell 0) Reference
      (Model.HiddenState × (History × first.Path)) := first.execute environment Reference state
  let update := fun entry : Model.HiddenState × (History × first.Path) =>
    (entry.1, (entry.2, ()))
  let advanced := State.mapHistory allocated update
  have zeroSeeded := runtimeAllocate_zero caller noQuantum m ell 0 environment Reference state
  have kept := BasisSeeded.mapHistory
    (Stage.StageCtx caller noQuantum m ell 0).quantumLayout.zeroLabel allocated zeroSeeded update
  have actual := Circuit.execute_id (model := Model) (allowAllocation := true)
    (environment := environment) (Reference := Reference) allocated
  have aligned : (Circuit.id (model := Model) (allowAllocation := true)
      (Stage.StageCtx caller noQuantum m ell 0)).execute environment Reference allocated =
      advanced := actual.trans (ExecutionState.executionState_mapClassical_congr _ rfl)
  have loaded := (congrArg (BasisSeeded.Holds
    (Stage.StageCtx caller noQuantum m ell 0).quantumLayout.zeroLabel) aligned).mpr kept
  have composed := BasisSeeded.seq first
    (.id (model := Model) (allowAllocation := true) (Stage.StageCtx caller noQuantum m ell 0))
    environment (Stage.StageCtx caller noQuantum m ell 0).quantumLayout.zeroLabel state loaded
  have physical := congrArg (seedBasis 0 (context_wires caller noQuantum m ell 0))
    (runtime_seed_zero_width_label N)
  have target := (runtime_seed_basis_prepared caller noQuantum m ell 0 N).symm.trans
    (physical.trans (runtime_seed_basis_zero caller noQuantum m ell 0))
  exact (congrArg (fun label => BasisSeeded.Holds label
    ((runtimePrepare caller noQuantum m ell 0 modulus).execute environment Reference state))
    target).mpr composed

/-- The real loader derives the canonical full physical seed from the original input domain. -/
lemma runtimePrepare_seed (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell width N : Nat)
    (positive : 0 < N) (fitted : N ≤ 2 ^ width)
    (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (environment : Model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference (Model.HiddenState × History))
    (source : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N) :
    1 % N < N ∧ 1 % N < 2 ^ width ∧
      BasisSeeded.Holds (preparedSeed caller noQuantum m ell width N)
        ((runtimePrepare caller noQuantum m ell width modulus).execute
          environment Reference state) := by
  have canonical : 1 % N < N := Nat.mod_lt 1 positive
  refine ⟨canonical, lt_of_lt_of_le canonical fitted, ?_⟩
  cases width with
  | zero =>
      exact runtimePrepare_zero_seeded caller noQuantum m ell N modulus
        environment Reference state
  | succ w =>
    let first := runtimeAllocate caller noQuantum m ell (w + 1)
    let same := context_wires caller noQuantum m ell (w + 1)
    let actualModulus := PreparationObservation.preparedInput caller noQuantum m ell (w + 1) modulus
    let allocated : State (Stage.StageCtx caller noQuantum m ell (w + 1)) Reference
        (Model.HiddenState × (History × first.Path)) := first.execute environment Reference state
    have reads := runtimeAllocate_read_supported caller noQuantum m ell (w + 1) modulus
      (fun value => value.toNat = N) environment Reference state source
    have zeroSeeded := runtimeAllocate_zero caller noQuantum m ell (w + 1)
      environment Reference state
    have initialSeeded := (congrArg (fun label => BasisSeeded.Holds label allocated)
      (runtime_seed_basis_zero caller noQuantum m ell (w + 1))).mpr zeroSeeded
    have loaded := seedProgram_positive_seeded w N positive same actualModulus environment
      Reference allocated reads initialSeeded
    have composed := BasisSeeded.seq first (seedProgram (w + 1) same actualModulus) environment
      (seedBasis (w + 1) same (seedLabel (w + 1) N)) state loaded
    have target := runtime_seed_basis_prepared caller noQuantum m ell (w + 1) N
    exact (congrArg (fun label => BasisSeeded.Holds label
      ((runtimePrepare caller noQuantum m ell (w + 1) modulus).execute
        environment Reference state)) target).mp composed

/-- A definite original store supplies its input-read domain beside any full reference density. -/
lemma runtime_ofValue_read_supported {ctx : RuntimeCtx .quantum} {observed : CShape}
    (Reference : Register) {History : Type} [Fintype History]
    (store : Store ctx) (hidden : Model.HiddenState) (history : History)
    (density : DensityOperator (ctx.register.prod Reference))
    (input : CInputRef ctx observed) (allowed : observed.Value → Prop)
    (actual : allowed (store.read input)) :
    ∀ entry, 0 < ((ExecutionState.ofValue (store, (hidden, history)) density).block entry).mass →
      allowed (entry.1.read input) := by
  intro entry positive
  by_cases same : entry = (store, (hidden, history))
  · subst entry
    exact actual
  · have block := ExecutionState.ofValue_block (store, (hidden, history)) entry density
    have empty := block.trans (ite_eq_right same)
    have absent : ((ExecutionState.ofValue (store, (hidden, history)) density).block entry).mass =
        0 := (congrArg DensityOperator.mass empty).trans DensityOperator.zero_mass
    exact False.elim ((lt_irrefl (0 : ℝ)) (lt_of_lt_of_eq positive absent))

/-- The original input encoding supplies the complete runtime seed with no extra support grant. -/
lemma runtimePrepare_ofValue_seed (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell width N : Nat)
    (positive : 0 < N) (fitted : N ≤ 2 ^ width)
    (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (store : Store caller) (actual : (store.read modulus).toNat = N)
    (environment : Model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (hidden : Model.HiddenState) (history : History)
    (density : DensityOperator (caller.register.prod Reference)) :
    1 % N < N ∧ 1 % N < 2 ^ width ∧
      BasisSeeded.Holds (preparedSeed caller noQuantum m ell width N)
        ((runtimePrepare caller noQuantum m ell width modulus).execute environment Reference
          (ExecutionState.ofValue (store, (hidden, history)) density)) := by
  have source := runtime_ofValue_read_supported Reference store hidden history density modulus
    (fun value => value.toNat = N) actual
  exact runtimePrepare_seed caller noQuantum m ell width N positive fitted modulus
    environment Reference (ExecutionState.ofValue (store, (hidden, history)) density) source

end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation
