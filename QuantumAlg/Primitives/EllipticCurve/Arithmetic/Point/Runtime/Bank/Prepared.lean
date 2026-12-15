/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Layout
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Scope.Execution
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Scope.Resources
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Scope.Hybrid
import all QuantumAlg.Core.Execution.Owned.Qubit.Prefix
import all QuantumAlg.Core.Execution.Owned.ClassicalInputs

/-!
# One actual full-bank preparation and one real scratch scope for two native calls

The complete workspace is prepared once and retained as owned live output.
The same lexical classical bit surrounds the original stored modulus loading,
both forward native products and unloading. Quantum cleanup is distinct from
release: the instruction language retains every prepared quantum system.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank.Prepared

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec BinaryLabelEncoding

abbrev freshWidth (w : Nat) := (RuntimeWorkspace.encoding w).width

abbrev layout (w : Nat) := (OwnedQubitPrefix.prefixLayout (freshWidth w)).toQuantumLayout

variable (w : Nat) {ctx : RuntimeCtx .quantum}
  (key : StorageKey) (fresh : key ∉ ctx.keys)
  (disjoint : List.Disjoint (layout w).identities ctx.physicalIdx)

abbrev post := ctx.addOwnedLayout key (layout w) fresh disjoint

variable {services : ClassicalOracleModel}
  (sameWires : (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wires =
    (post w key fresh disjoint).quantumLayout.wires)
  (input : CInputRef ctx (.unsignedWord (w + 1))) (ports : RuntimeCoordinates.Ports)

/-- The original runtime input remains the same structural read beneath quantum preparation. -/
def source : CInputRef (post w key fresh disjoint) (.unsignedWord (w + 1)) :=
  input.underOwnedLayout key (layout w) fresh disjoint

/-- The complete actual workspace is prepared once, independently of the stored modulus value. -/
def prepare : Circuit (StoredWordInput.model services) ctx (post w key fresh disjoint) :=
  .prepareZero ctx key (layout w) fresh disjoint

/-- The one actual lexical scratch context around the complete bank lifetime. -/
abbrev scratchCtx := (post w key fresh disjoint).addWorkspace
  (post w key fresh disjoint).canonicalFreshKey .bit
  (post w key fresh disjoint).canonicalFreshKey_fresh

/-- The original point/window body is supplied as a fixed Circuit, never as a value callback. -/
def hybridScope
    (program : Circuit (StoredWordInput.model services)
      (scratchCtx w key fresh disjoint) (scratchCtx w key fresh disjoint)) :
    Circuit (StoredWordInput.model services)
      (post w key fresh disjoint) (post w key fresh disjoint) :=
  StoredWordScope.hybridCode (QubitLayout.canonical (prefixEncoding w).width) sameWires
    (modulusWord w) (source w key fresh disjoint input)
    (post w key fresh disjoint).canonicalFreshKey
    (post w key fresh disjoint).canonicalFreshKey_fresh program

/-- This shared outer constructor performs exactly one actual quantum-bank preparation. -/
def hybridCode
    (program : Circuit (StoredWordInput.model services)
      (scratchCtx w key fresh disjoint) (scratchCtx w key fresh disjoint)) :
    Circuit (StoredWordInput.model services) ctx (post w key fresh disjoint) :=
  .seq (prepare w key fresh disjoint)
    (hybridScope w key fresh disjoint sameWires input program)

/-- A concrete body containing both literal forward native lists on the same physical bank. -/
def nativeBody : Circuit (StoredWordInput.model services)
    (scratchCtx w key fresh disjoint) (scratchCtx w key fresh disjoint) :=
  .unitary (StoredWordScope.native (QubitLayout.canonical (prefixEncoding w).width) sameWires
    (post w key fresh disjoint).canonicalFreshKey
    (post w key fresh disjoint).canonicalFreshKey_fresh (twoGates w ports))

/-- Both real forward calls occur inside the same actual load/scratch/unload scope. -/
def scope : Circuit (StoredWordInput.model services)
    (post w key fresh disjoint) (post w key fresh disjoint) :=
  hybridScope w key fresh disjoint sameWires input
    (nativeBody w key fresh disjoint sameWires ports)

/-- This actual constructor allocates the full bank once and never nests allocation per call. -/
def code : Circuit (StoredWordInput.model services) ctx (post w key fresh disjoint) :=
  hybridCode w key fresh disjoint sameWires input
    (nativeBody w key fresh disjoint sameWires ports)

lemma source_read (store : Store ctx) :
    (store.pushOwnedLayout key (layout w) fresh disjoint).read
      (source w key fresh disjoint input) = store.read input :=
  Store.read_pushOwnedLayout_underOwnedLayout store key (layout w) fresh disjoint input

/-- There are exactly as many physical preparation events as real full-workspace qubits. -/
lemma prepare_events (path : (prepare (services := services) w key fresh disjoint).Path) :
    (prepare w key fresh disjoint).eventTrace path =
      List.replicate (freshWidth w)
        (.preparation (model := StoredWordInput.model services) (2 : ℕ+)) := by
  exact ZeroPreparation.zeroPreparation_uniform_trace AlgorithmGate.model .empty
    (layout w) 2 (fun _ => rfl) BitWord.model services

/-- Complete event order contains one real bank allocation and the actual two-call scope. -/
lemma code_eventTrace
    (path : (code (services := services) w key fresh disjoint sameWires input ports).Path) :
    (code w key fresh disjoint sameWires input ports).eventTrace path =
      List.replicate (freshWidth w)
        (.preparation (model := StoredWordInput.model services) (2 : ℕ+)) ++
      (scope w key fresh disjoint sameWires input ports).eventTrace path.2 := by
  change ((prepare w key fresh disjoint).seq
    (scope w key fresh disjoint sameWires input ports)).Path at path
  change (prepare w key fresh disjoint).eventTrace path.1 ++
    (scope w key fresh disjoint sameWires input ports).eventTrace path.2 = _
  rw [prepare_events]

/-- Both stored-word boundaries pay for all w+1 actual input reads and both clear instructions. -/
lemma scope_classical_weight
    (path : (scope (services := services) w key fresh disjoint sameWires input ports).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((scope w key fresh disjoint sameWires input ports).resourcePool path) = 2 * (w + 3) :=
  StoredWordScope.code_classical_weight _ sameWires (modulusWord w)
    (source w key fresh disjoint input) _ _ (twoGates w ports) path

/-- Every runtime workspace system, including independent pads and saved history, is counted. -/
lemma prepared_width : freshWidth w = RuntimeWorkspace.widthBudget w :=
  RuntimeWorkspace.encoding_width w

/-- The actual scratch cell is live beside the retained full quantum bank at the resident peak. -/
lemma scope_peakResidentSpace
    (path : (scope (services := services) w key fresh disjoint sameWires input ports).Path) :
    (scope w key fresh disjoint sameWires input ports).peakResidentSpace path =
      SpacePool.ofShape .bit + (post w key fresh disjoint).residentSpace :=
  StoredWordScope.code_peakResidentSpace _ sameWires (modulusWord w)
    (source w key fresh disjoint input) _ _ (twoGates w ports) path

lemma scope_peakAuxiliarySpace
    (path : (scope (services := services) w key fresh disjoint sameWires input ports).Path) :
    (scope w key fresh disjoint sameWires input ports).peakAuxiliarySpace path =
      SpacePool.ofShape .bit + (post w key fresh disjoint).auxiliarySpace :=
  StoredWordScope.code_peakAuxiliarySpace _ sameWires (modulusWord w)
    (source w key fresh disjoint input) _ _ (twoGates w ports) path

/-- Full prefix execution adds no hidden free reads around its paid classical scope. -/
lemma code_classical_weight
    (path : (code (services := services) w key fresh disjoint sameWires input ports).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code w key fresh disjoint sameWires input ports).resourcePool path) = 2 * (w + 3) := by
  change ((prepare w key fresh disjoint).seq
    (scope w key fresh disjoint sameWires input ports)).Path at path
  change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
    (ResourcePool.ofList ((prepare w key fresh disjoint).eventTrace path.1 ++
      (scope w key fresh disjoint sameWires input ports).eventTrace path.2)) = _
  rw [prepare_events, ResourcePool.ofList_append,
    ResourcePool.weightedCount_add, ResourcePool.ofList_replicate]
  simp only [ResourcePool.scale, ResourcePool.weightedCount_nsmul,
    ResourcePool.weightedCount_singleton,
    Resource.Event.classicalOperationWeight, Nat.mul_zero, zero_add]
  exact scope_classical_weight w key fresh disjoint sameWires input ports path.2

private lemma prepare_peakResident
    (path : (prepare (services := services) w key fresh disjoint).Path) :
    (prepare w key fresh disjoint).peakResidentSpace path =
      (post w key fresh disjoint).residentSpace := by
  change SpacePool.max ctx.residentSpace
    (SpacePool.max (post w key fresh disjoint).residentSpace 0) = _
  rw [SpacePool.max_zero]
  apply SpacePool.max_eq_right
  rw [RuntimeCtx.residentSpace_addOwnedLayout]
  intro axis
  change ctx.residentSpace axis ≤ _ + ctx.residentSpace axis
  omega

private lemma prepare_peakAuxiliary
    (path : (prepare (services := services) w key fresh disjoint).Path) :
    (prepare w key fresh disjoint).peakAuxiliarySpace path =
      (post w key fresh disjoint).auxiliarySpace := by
  change SpacePool.max ctx.auxiliarySpace
    (SpacePool.max (post w key fresh disjoint).auxiliarySpace 0) = _
  rw [SpacePool.max_zero]
  apply SpacePool.max_eq_right
  rw [RuntimeCtx.auxiliarySpace_addOwnedLayout]
  intro axis
  change ctx.auxiliarySpace axis ≤ _ + ctx.auxiliarySpace axis
  omega

/-- The single real preparation and complete scratch scope are both counted at the same peak. -/
lemma code_peakResidentSpace
    (path : (code (services := services) w key fresh disjoint sameWires input ports).Path) :
    (code w key fresh disjoint sameWires input ports).peakResidentSpace path =
      SpacePool.ofShape .bit + (post w key fresh disjoint).residentSpace := by
  change ((prepare w key fresh disjoint).seq
    (scope w key fresh disjoint sameWires input ports)).Path at path
  change ((prepare w key fresh disjoint).seq
    (scope w key fresh disjoint sameWires input ports)).peakResidentSpace path = _
  rw [Circuit.peakResidentSpace_seq, prepare_peakResident, scope_peakResidentSpace]
  apply SpacePool.max_eq_right
  exact le_add_of_nonneg_left zero_le

lemma code_peakAuxiliarySpace
    (path : (code (services := services) w key fresh disjoint sameWires input ports).Path) :
    (code w key fresh disjoint sameWires input ports).peakAuxiliarySpace path =
      SpacePool.ofShape .bit + (post w key fresh disjoint).auxiliarySpace := by
  change ((prepare w key fresh disjoint).seq
    (scope w key fresh disjoint sameWires input ports)).Path at path
  change ((prepare w key fresh disjoint).seq
    (scope w key fresh disjoint sameWires input ports)).peakAuxiliarySpace path = _
  rw [Circuit.peakAuxiliarySpace_seq, prepare_peakAuxiliary, scope_peakAuxiliarySpace]
  apply SpacePool.max_eq_right
  exact le_add_of_nonneg_left zero_le

/-- All freshly prepared quantum systems remain owned and live in the exact post context. -/
lemma post_wires : (post w key fresh disjoint).quantumWires =
    (layout w).wires ++ ctx.quantumWires :=
  RuntimeCtx.runtimeCtx_quantumWires_addOwnedLayout ctx key (layout w) fresh disjoint

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank.Prepared
