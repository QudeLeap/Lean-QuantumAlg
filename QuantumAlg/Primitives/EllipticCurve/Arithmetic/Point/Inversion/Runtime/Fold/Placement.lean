/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Half
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Reuse.Native
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Fold.Comparison.Gates

/-!
# Actual full-bank placement of fixed runtime Fold source ports

Original Fold physical placement precedes real coherent N lowering. Every
complete intrinsic Work2 is then oriented by Normal, optionally receives
the original complete Reuse role permutation, and is injected into the old
capacity frame beside all actual runtime/window complements. Only this
fully lowered word is compiled on the complete bank quantum layout.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldPlacement

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec BinaryLabelEncoding FoldPorts
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

/-- Public caller role chooses the original complete native geometry, independently of all data. -/
inductive Role where
  | normal
  | reuse

/-- Original Fold addresses, coherent N, full orientation/role and physical m-to-C injection. -/
def word {w width : Nat} (role : Role) (within : width ≤ w + 1)
    (gates : List (GateSpec (MAU.Addition.Gidney.encoding (width + 3)))) :
    List (GateSpec (RuntimeBank.prefixEncoding w)) :=
  match role with
  | .normal => Runtime.bankWord within (FoldComparisonPlacement.placeGates width gates)
  | .reuse => Reuse.bankWord within (FoldComparisonPlacement.placeGates width gates)

private lemma mapFour_append {A B C D E : Type} (one : A → B) (two : B → C)
    (three : C → D) (four : D → E) (first second : List A) :
    ((((first ++ second).map one).map two).map three).map four =
      (((first.map one).map two).map three).map four ++
        (((second.map one).map two).map three).map four := by
  simp only [List.map_append]

private lemma focus_append (width : Nat)
    (first second : List (GateSpec (MAU.Addition.Gidney.encoding (width + 3)))) :
    FoldComparisonPlacement.placeGates width (first ++ second) =
      FoldComparisonPlacement.placeGates width first ++
        FoldComparisonPlacement.placeGates width second := by
  exact mapFour_append
    (FoldComparisonFocus.placement (width + 3)).placeGate
    (GateSpec.insertMiddle (FoldComparisonPlacement.middleEncoding width))
    (GateSpec.prodRight (wordEncoding (width + 3)))
    (FoldComparisonPlacement.packedPlacement width).placeGate first second

lemma word_append {w width : Nat} (role : Role) (within : width ≤ w + 1)
    (first second : List (GateSpec (MAU.Addition.Gidney.encoding (width + 3)))) :
    word role within (first ++ second) = word role within first ++ word role within second := by
  cases role with
  | normal =>
      exact (congrArg (Runtime.bankWord within) (focus_append width first second)).trans
        (Runtime.bankWord_append within _ _)
  | reuse =>
      exact (congrArg (Reuse.bankWord within) (focus_append width first second)).trans
        (Reuse.bankWord_append within _ _)

/-- Each stored arm is fully lowered before code construction; the source count stays genuine. -/
def chunks {w width sourceCount : Nat} (role : Role) (within : width ≤ w + 1)
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) sourceCount)) :
    List (StoredNative.Chunk (RuntimeBank.prefixEncoding w) sourceCount) :=
  transform (word role within) body

/-- Actual source reads select the same full ordered native word after complete placement. -/
lemma selected_word {w width sourceCount : Nat} (role : Role) (within : width ≤ w + 1)
    {ctx : RuntimeCtx .quantum} (inputs : Fin sourceCount → CInputRef ctx .bit)
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) sourceCount))
    (store : Store ctx) :
    StoredNative.word inputs (chunks role within body) store =
      word role within (StoredNative.word inputs body store) := by
  unfold chunks
  apply word_transform _ _ (word_append role within)
  cases role <;> rfl

/-- A genuine false N preserves the complete arbitrary full-capacity source and window bank. -/
lemma word_disabled {w width : Nat} (role : Role) (within : width ≤ w + 1)
    (gates : List (GateSpec (MAU.Addition.Gidney.encoding (width + 3))))
    (state : RuntimeBank.Prefix w)
    (disabled : (ControlledResidentWidthPlacement.source within state.2.1).2.2.1 = false) :
    stepList (word role within gates) state = state := by
  cases role with
  | normal => exact Runtime.bankWord_disabled within _ state disabled
  | reuse => exact Reuse.bankWord_disabled within _ state disabled

private lemma outside_complements {Workspace Core Extra : Type}
    (workspace : BinaryLabelEncoding Workspace) (core : BinaryLabelEncoding Core)
    (extra : BinaryLabelEncoding Extra) (gates : List (GateSpec core))
    (state : Workspace × (Core × Extra)) :
    (stepList ((gates.map (GateSpec.prodLeft extra)).map
      (GateSpec.prodRight workspace)) state).1 = state.1 ∧
      (stepList ((gates.map (GateSpec.prodLeft extra)).map
        (GateSpec.prodRight workspace)) state).2.2 = state.2.2 := by
  have actual := StoredNative.PhysicalPlacement.stored_native_outside_step
    workspace core extra gates (stepList gates) (fun _ => rfl) state
  have workspaceResult :=
    congrArg (fun value : Workspace × (Core × Extra) => value.1) actual
  have extraResult :=
    congrArg (fun value : Workspace × (Core × Extra) => value.2.2) actual
  exact ⟨workspaceResult, extraResult⟩

/-- The actual runtime workspace and original window suffix remain in the full placed frame. -/
lemma word_complements {w width : Nat} (role : Role) (within : width ≤ w + 1)
    (gates : List (GateSpec (MAU.Addition.Gidney.encoding (width + 3))))
    (state : RuntimeBank.Prefix w) :
    (stepList (word role within gates) state).1 = state.1 ∧
      (stepList (word role within gates) state).2.2 = state.2.2 := by
  cases role with
  | normal =>
      exact outside_complements (RuntimeWorkspace.encoding w) (Frame.encoding (w + 1))
        (RuntimeBank.suffixEncoding w)
        (Runtime.capacityWord within (FoldComparisonPlacement.placeGates width gates)) state
  | reuse =>
      exact outside_complements (RuntimeWorkspace.encoding w) (Frame.encoding (w + 1))
        (RuntimeBank.suffixEncoding w)
        (Reuse.capacityWord within (FoldComparisonPlacement.placeGates width gates)) state

/-- No placement removes any genuine paid optional copy or its actual scratch clears. -/
lemma optionalCount_chunks {w width sourceCount : Nat} (role : Role) (within : width ≤ w + 1)
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) sourceCount)) :
    StoredNative.optionalCount (chunks role within body) = StoredNative.optionalCount body :=
  transform_optionalCount _ body

variable {w width sourceCount : Nat} {ctx : RuntimeCtx .quantum}
  {services : ClassicalOracleModel} (role : Role) (within : width ≤ w + 1)
  (inputs : Fin sourceCount → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) sourceCount))

/-- Actual full-bank code is compiled only after complete physical placement of every arm. -/
def code (allowAllocation : Bool := true) :
    Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  StoredNative.code (allowAllocation := allowAllocation) (QubitLayout.canonical _) sameWires
    inputs scratch (chunks role within body)

/-- Every real complete path retains the full original paid classical source-copy charge. -/
lemma code_classical_weight (allowAllocation : Bool)
    (path : (code (services := services) role within inputs scratch sameWires body
      allowAllocation).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code role within inputs scratch sameWires body allowAllocation).resourcePool path) =
      3 * StoredNative.optionalCount body := by
  exact (StoredNative.code_classical_weight (Data := RuntimeBank.Prefix w)
    (encoding := RuntimeBank.prefixEncoding w) (n := sourceCount) (ctx := ctx)
    (services := services) (allowAllocation := allowAllocation)
    (QubitLayout.canonical _) sameWires inputs scratch (chunks role within body) path).trans
      (congrArg (fun count : Nat => 3 * count) (optionalCount_chunks role within body))

/-- Full CQ execution retains arbitrary Store, hidden data, complete History and Reference. -/
lemma code_execute (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (allowAllocation : Bool := true) :
    (code role within inputs scratch sameWires body allowAllocation).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (StoredNative.operator (allowAllocation := allowAllocation) (services := services)
          (QubitLayout.canonical _) sameWires inputs scratch (chunks role within body)
          entry.1 environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let actual := StoredNative.record (allowAllocation := allowAllocation)
              (services := services) (QubitLayout.canonical _) sameWires inputs scratch
              (chunks role within body) entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  StoredNative.code_execute (allowAllocation := allowAllocation)
    _ sameWires inputs scratch _ environment Reference state

end

end Inversion.Runtime.FoldPlacement

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
