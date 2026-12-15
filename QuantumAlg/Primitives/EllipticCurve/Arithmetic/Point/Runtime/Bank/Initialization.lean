/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Prepared.Execution
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Prepared
import all QuantumAlg.Components.Encoded.Circuit.Preparation
import all QuantumAlg.Core.Execution.Preparation.Seeded

/-!
# Actual initial Window and runtime-workspace preparation on disjoint wires

The initial Window occupies the fixed physical suffix from its allocation.
The existing runtime preparation then allocates the reserved prefix. Both
actual preparation records remain in the history, all caller storage survives,
and their costs include every system once. This empty-register construction
is used only at initialization, never as a cleanup operation between queries.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank

namespace Initialization

open Execution EncodedBit BinaryLabelEncoding
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

abbrev windowWidth (w : Nat) := (Window.encoding (w + 1)).width

/-- The original Window is allocated after the reserved runtime prefix from the start. -/
abbrev windowLayout (w : Nat) :=
  OwnedQubitPrefix.inputLayout (Prepared.freshWidth w) (windowWidth w)

variable (base : RuntimeCtx .quantum) (w : Nat) (empty : base.quantumWires = [])
  (windowKey : StorageKey) (windowFresh : windowKey ∉ base.keys)

include empty in
lemma window_disjoint :
    List.Disjoint (windowLayout w).toQuantum.identities base.physicalIdx := by
  rw [RuntimeCtx.physicalIdx_eq_map_quantumWires, empty, List.map_nil]
  simp only [List.disjoint_nil_right]

abbrev windowCtx := base.addOwnedLayout windowKey (windowLayout w).toQuantum windowFresh
  (window_disjoint base w empty)

lemma window_wires :
    (windowLayout w).toQuantum.wires =
      (windowCtx base w empty windowKey windowFresh).quantumLayout.wires :=
  Window.Initialization.Prepared.sameWires base (w + 1) (windowLayout w)
    windowKey windowFresh (window_disjoint base w empty) empty

lemma prefix_disjoint :
    List.Disjoint (Prepared.layout w).identities
      (windowCtx base w empty windowKey windowFresh).physicalIdx := by
  rw [RuntimeCtx.physicalIdx_eq_map_quantumWires,
    RuntimeCtx.runtimeCtx_quantumWires_addOwnedLayout, empty, List.append_nil]
  have actual := OwnedQubitPrefix.prefix_disjoint (Prepared.freshWidth w) (windowWidth w)
  rw [RuntimeCtx.physicalIdx_eq_map_quantumWires, OwnedQubitPrefix.pre,
    RuntimeCtx.runtimeCtx_quantumWires_addOwnedLayout, RuntimeCtx.runtimeCtx_empty_quantumWires,
    List.append_nil] at actual
  exact actual

variable (prefixKey : StorageKey)
  (prefixFresh : prefixKey ∉ (windowCtx base w empty windowKey windowFresh).keys)

abbrev completeCtx :=
  (windowCtx base w empty windowKey windowFresh).addOwnedLayout prefixKey
    (Prepared.layout w) prefixFresh (prefix_disjoint base w empty windowKey windowFresh)

/-- The complete ordered wires are exactly the canonical workspace-before-Window interface. -/
lemma complete_wires :
    (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wires =
      (completeCtx base w empty windowKey windowFresh prefixKey prefixFresh).quantumLayout.wires :=
    by
  rw [RuntimeCtx.quantumLayout_wires, RuntimeCtx.runtimeCtx_quantumWires_addOwnedLayout,
    RuntimeCtx.runtimeCtx_quantumWires_addOwnedLayout, empty, List.append_nil]
  have actual := OwnedQubitPrefix.post_canonical_wires
    (Prepared.freshWidth w) (windowWidth w)
  rw [RuntimeCtx.quantumLayout_wires, OwnedQubitPrefix.post,
    RuntimeCtx.runtimeCtx_quantumWires_addOwnedLayout, OwnedQubitPrefix.pre,
    RuntimeCtx.runtimeCtx_quantumWires_addOwnedLayout, RuntimeCtx.runtimeCtx_empty_quantumWires,
    List.append_nil] at actual
  exact actual

/-- Exactly the old Window preparation followed by the actual runtime-prefix preparation. -/
def code (services : ClassicalOracleModel) :
    Circuit (StoredWordInput.model services) base
      (completeCtx base w empty windowKey windowFresh prefixKey prefixFresh) :=
  (Window.Initialization.Prepared.prepare base (w + 1) (windowLayout w)
    windowKey windowFresh (window_disjoint base w empty) services).seq
    (Prepared.prepare w prefixKey prefixFresh
      (prefix_disjoint base w empty windowKey windowFresh))

/-- Every original structural read survives the actual two owned-storage extensions. -/
lemma source_read {shape : CShape} (input : CInputRef base shape) (store : Store base) :
    ((store.pushOwnedLayout windowKey (windowLayout w).toQuantum windowFresh
      (window_disjoint base w empty)).pushOwnedLayout prefixKey (Prepared.layout w)
        prefixFresh (prefix_disjoint base w empty windowKey windowFresh)).read
      ((input.underOwnedLayout windowKey (windowLayout w).toQuantum windowFresh
        (window_disjoint base w empty)).underOwnedLayout prefixKey (Prepared.layout w)
          prefixFresh (prefix_disjoint base w empty windowKey windowFresh)) = store.read input :=
  (Store.read_pushOwnedLayout_underOwnedLayout _ prefixKey (Prepared.layout w)
    prefixFresh (prefix_disjoint base w empty windowKey windowFresh) _).trans
    (Store.read_pushOwnedLayout_underOwnedLayout store windowKey (windowLayout w).toQuantum
      windowFresh (window_disjoint base w empty) input)

private lemma product_zero {Left Right : Type}
    (left : BinaryLabelEncoding Left) (right : BinaryLabelEncoding Right)
    (first : Left) (last : Right) (leftZero : (left.encode first).val = 0)
    (rightZero : (right.encode last).val = 0) :
    ((BinaryLabelEncoding.prod left right).encode (first, last)).val = 0 := by
  rw [BinaryLabelEncoding.prod_encode, UnitaryCircuit.prodEquiv_value, leftZero, rightZero]
  simp only [Nat.mul_zero, Nat.add_zero]

/-- The declared complete workspace zero includes both pads, both flags and all saved history. -/
lemma workspace_zero_encode :
    (RuntimeWorkspace.encoding w).encode (RuntimeWorkspace.zero w) = 0 := by
  apply Fin.ext
  unfold RuntimeWorkspace.encoding RuntimeWorkspace.zero
  apply product_zero
  · rfl
  · apply product_zero
    · repeat' apply product_zero
      all_goals rfl
    · exact product_zero _ _ _ _ rfl
        (MAU.Multiplication.RuntimeModulus.Bank.zeroHistory_encoding (w + 1) w)

private lemma workspace_zero_basis :
    (OwnedQubitPrefix.prefixLayout (Prepared.freshWidth w)).basisEquiv.symm
      ((RuntimeWorkspace.encoding w).encode (RuntimeWorkspace.zero w)) =
        (BasisPreparation.zero (Prepared.layout w)).value := by
  funext index
  change (BinaryBasis.bigEndianEquiv (RuntimeWorkspace.encoding w).width).symm
    ((RuntimeWorkspace.encoding w).encode (RuntimeWorkspace.zero w)) index = 0
  rw [workspace_zero_encode, BinaryBasis.bigEndianEquiv_symm_value]
  change finTwoEquiv.symm ((0 : Nat).testBit index.rev.val) = 0
  rw [Nat.zero_testBit]
  rfl

/-- This full label fixes the entire fresh workspace and the entire original Window to zero. -/
def zeroBasis :
    (completeCtx base w empty windowKey windowFresh prefixKey prefixFresh).register.Index :=
  basisOfEqualWires (QubitLayout.canonical (prefixEncoding w).width).toQuantum
    (completeCtx base w empty windowKey windowFresh prefixKey prefixFresh).quantumLayout
    (complete_wires base w empty windowKey windowFresh prefixKey prefixFresh)
    ((QubitLayout.canonical _).basisEquiv.symm
      ((prefixEncoding w).encode (RuntimeWorkspace.zero w, Window.Initialization.zeroRaw (w + 1))))

private lemma prepared_zero_basis :
    preparedLocalBasisEquiv (windowCtx base w empty windowKey windowFresh) prefixKey
      (Prepared.layout w) prefixFresh (prefix_disjoint base w empty windowKey windowFresh)
      ((BasisPreparation.zero (Prepared.layout w)).value,
        Window.Initialization.Stored.basis (windowLayout w)
          (window_wires base w empty windowKey windowFresh)
          (Window.Initialization.zeroRaw (w + 1))) =
      zeroBasis base w empty windowKey windowFresh prefixKey prefixFresh := by
  have actual := EncodedPreparation.prepared_basis (RuntimeWorkspace.encoding w)
    (Window.encoding (w + 1)) prefixKey
    (OwnedQubitPrefix.prefixLayout (Prepared.freshWidth w)) prefixFresh
    (prefix_disjoint base w empty windowKey windowFresh) (windowLayout w)
    (window_wires base w empty windowKey windowFresh) (QubitLayout.canonical _)
    (complete_wires base w empty windowKey windowFresh prefixKey prefixFresh)
    (RuntimeWorkspace.zero w) (Window.Initialization.zeroRaw (w + 1))
  rw [workspace_zero_basis] at actual
  exact actual

/-- The actual two preparations produce the complete zero label with every real history retained. -/
lemma code_zero_supported (services : ClassicalOracleModel)
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History)) :
    BasisSeeded.Holds (zeroBasis base w empty windowKey windowFresh prefixKey prefixFresh)
      ((code base w empty windowKey windowFresh prefixKey prefixFresh services).execute
        environment Reference state) := by
  let first := Window.Initialization.Prepared.prepare base (w + 1) (windowLayout w)
    windowKey windowFresh (window_disjoint base w empty) services
  let second := Prepared.prepare (services := services) w prefixKey prefixFresh
    (prefix_disjoint base w empty windowKey windowFresh)
  have oldSeed := Window.Initialization.Prepared.zero_supported base (w + 1) (windowLayout w)
    windowKey windowFresh (window_disjoint base w empty) empty services environment Reference state
  have appended := Circuit.prepareZero_preserves_seed prefixKey (Prepared.layout w)
    prefixFresh (prefix_disjoint base w empty windowKey windowFresh) environment
    (first.execute environment Reference state) _ oldSeed
  have complete : BasisSeeded.Holds
      (zeroBasis base w empty windowKey windowFresh prefixKey prefixFresh)
      (second.execute environment Reference (first.execute environment Reference state)) := by
    rw [prepared_zero_basis base w empty windowKey windowFresh prefixKey prefixFresh] at appended
    exact appended
  change BasisSeeded.Holds _ ((first.seq second).execute environment Reference state)
  rw [Circuit.execute_seq]
  exact BasisSeeded.mapHistory _ _ complete _

/-- Both true preparation paths are present and charged; no borrowed system replaces a fresh one. -/
lemma code_events (services : ClassicalOracleModel)
    (path : (code base w empty windowKey windowFresh prefixKey prefixFresh services).Path) :
    (code base w empty windowKey windowFresh prefixKey prefixFresh services).eventTrace path =
      List.replicate (windowWidth w)
        (.preparation (model := StoredWordInput.model services) (2 : ℕ+)) ++
      List.replicate (Prepared.freshWidth w)
        (.preparation (model := StoredWordInput.model services) (2 : ℕ+)) := by
  change (Window.Initialization.Prepared.prepare base (w + 1) (windowLayout w)
    windowKey windowFresh (window_disjoint base w empty) services).eventTrace path.1 ++
    (Prepared.prepare (services := services) w prefixKey prefixFresh
      (prefix_disjoint base w empty windowKey windowFresh)).eventTrace path.2 = _
  congr 1
  · exact ZeroPreparation.zeroPreparation_uniform_trace AlgorithmGate.model .empty
      (windowLayout w).toQuantum 2 (fun _ => rfl) BitWord.model services
  · exact Prepared.prepare_events w prefixKey prefixFresh
      (prefix_disjoint base w empty windowKey windowFresh) path.2

end

end Initialization

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
