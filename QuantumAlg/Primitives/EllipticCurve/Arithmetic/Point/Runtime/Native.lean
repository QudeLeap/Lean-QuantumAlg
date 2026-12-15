/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Coordinates

/-!
# The actual saved-history runtime multiplication list in the complete point bank

This emits the original runtime multiplication primitives at the declared actual
point/workspace positions. The complete complement is retained. The canonical
product equation is expressed in those actual wire-derived coordinates; later
readout and paid input loading must connect the caller's named point values to
these coordinates before claiming a complete point/window arithmetic backend.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeNative

noncomputable section

open QuantumAlg EncodedBit GateSpec BinaryLabelEncoding
open QuantumAlg.MAU.Multiplication.RuntimeModulus
open RuntimeCoordinates

private lemma bool_total : Function.Surjective BinaryLabelEncoding.bool.encode := by
  intro label
  obtain ⟨value, rfl⟩ := finTwoEquiv.symm.surjective label
  refine ⟨value, ?_⟩
  cases value <;> rfl

private lemma history_total (n count : Nat) :
    Function.Surjective (Bank.historyEncoding n count).encode := by
  induction count with
  | zero => exact fun label => ⟨label, rfl⟩
  | succ count ih =>
      exact MAU.Inversion.SharedEEA.Scanned.product_total _ _ ih
        (fun label => ⟨label, rfl⟩)

private lemma native_total (n : Nat) : Function.Surjective (nativeEncoding n).encode :=
  MAU.Inversion.SharedEEA.Scanned.product_total _ _
    (MAU.Inversion.SharedEEA.Scanned.product_total _ _
      (fun label => ⟨label, rfl⟩)
      (MAU.Inversion.SharedEEA.Scanned.product_total _ _
        (MAU.Inversion.SharedEEA.Scanned.product_total _ _
          (fun label => ⟨label, rfl⟩) (fun label => ⟨label, rfl⟩)) bool_total)) bool_total

private lemma inputs_total (n count : Nat) :
    Function.Surjective (Bank.inputEncoding n count).encode := by
  induction count with
  | zero => exact native_total n
  | succ count ih =>
      exact MAU.Inversion.SharedEEA.Scanned.product_total _ _ ih
        (MAU.Inversion.SharedEEA.Scanned.product_total _ _ bool_total bool_total)

lemma source_total (w : Nat) : Function.Surjective (bankEncoding w).encode :=
  MAU.Inversion.SharedEEA.Scanned.product_total _ _
    (history_total (w + 1) w) (inputs_total (w + 1) w)

lemma workspace_total (w : Nat) :
    Function.Surjective (RuntimeWorkspace.encoding w).encode :=
  MAU.Inversion.SharedEEA.Scanned.product_total _ _ (fun label => ⟨label, rfl⟩)
    (MAU.Inversion.SharedEEA.Scanned.product_total _ _
      (MAU.Inversion.SharedEEA.Scanned.product_total _ _ bool_total
        (MAU.Inversion.SharedEEA.Scanned.product_total _ _ bool_total
          (MAU.Inversion.SharedEEA.Scanned.product_total _ _ bool_total bool_total)))
      (MAU.Inversion.SharedEEA.Scanned.product_total _ _
        (fun label => ⟨label, rfl⟩) (history_total (w + 1) w)))

lemma target_total (w capacity : Nat) :
    Function.Surjective (RuntimeWorkspace.prefixEncoding w capacity).encode :=
  MAU.Inversion.SharedEEA.Scanned.product_total _ _ (workspace_total w)
    (Frame.encoding_surjective capacity)

/-- Actual source grouping and every complement position come from the physical injection. -/
def placement {w capacity : Nat} (within : w ≤ capacity) (ports : Ports) :=
  (bankSubsystem within ports).full (source_total w) (target_total w capacity)

/-- Every original runtime primitive is actually emitted at the chosen physical positions. -/
def gates {w capacity : Nat} (within : w ≤ capacity) (ports : Ports) :
    List (GateSpec (RuntimeWorkspace.prefixEncoding w capacity)) :=
  (Bank.gates (w + 1) w).map
    ((bankSubsystem within ports).placeGate (source_total w) (target_total w capacity))

/-- The complete selected subsystem has the exact original product-list action. -/
lemma gates_step {w capacity : Nat} (within : w ≤ capacity) (ports : Ports)
    (state : RuntimeWorkspace.Data w × Frame.Raw capacity) :
    stepList (gates within ports) state =
      (placement within ports).step
        (fun pair => (stepList (Bank.gates (w + 1) w) pair.1, pair.2)) state :=
  (bankSubsystem within ports).placeGates_step (source_total w) (target_total w capacity)
    (Bank.gates (w + 1) w) state

/-- Original elementary event order is preserved, including every saved-history operation. -/
lemma gates_events {w capacity : Nat} (within : w ≤ capacity) (ports : Ports) :
    (gates within ports).map (GateSpec.event .empty) =
      (QuantumAlg.MAU.Multiplication.RuntimeModulus.gates (w + 1) w).map
        (GateSpec.event .empty) := by
  unfold gates
  erw [List.map_map]
  simp only [Function.comp_def, WireSubsystem.placeGate_event]
  exact Bank.events (w + 1) w

/-- The literal gate list is phase-correct on the complete ambient quantum frame. -/
lemma gates_realizes {w capacity : Nat} (within : w ≤ capacity) (ports : Ports)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (RuntimeWorkspace.prefixEncoding w capacity)
      (programList (QubitLayout.canonical _) .empty (gates within ports)) environment
      (stepList (gates within ports)) :=
  realizesList (QubitLayout.canonical _) .empty (gates within ports) environment

/-- Canonical native coordinates produce the true product while preserving the full complement. -/
lemma canonical_product {w capacity : Nat} (within : w ≤ capacity) (ports : Ports)
    (state : RuntimeWorkspace.Data w × Frame.Raw capacity)
    (p a b : Word (w + 1)) (borrowed : Bool) (saved : Saved w)
    (ha : a.val < p.val) (hb : b.val < p.val) (padded : 2 * p.val ≤ 2 ^ (w + 1))
    (input : ((placement within ports).grouping state).1 =
      (Bank.zeroHistory (w + 1) w,
        Bank.inputSeed (w + 1) w ((p, ((a, b), false)), borrowed) saved)) :
    (placement within ports).grouping (stepList (gates within ports) state) =
      ((Bank.zeroHistory (w + 1) w,
        Bank.inputSeed (w + 1) w
          ((p, ((a, productWord p a b (by omega) (savedValue w saved)), false)), borrowed)
          saved), ((placement within ports).grouping state).2) := by
  rw [gates_step]
  unfold FullPlacement.step
  rw [Equiv.apply_symm_apply]
  change (stepList (Bank.gates (w + 1) w) ((placement within ports).grouping state).1,
    ((placement within ports).grouping state).2) = _
  rw [input, Bank.canonical_product (w + 1) w p a b borrowed saved ha hb padded]

/-- Every actual bit outside the native subsystem remains unchanged for arbitrary labels. -/
lemma retained_bit {w capacity : Nat} (within : w ≤ capacity) (ports : Ports)
    (bit : EncodedBit (RuntimeWorkspace.prefixEncoding w capacity))
    (outside : bit.wire ∉ Set.range (bankSubsystem within ports).wires)
    (state : RuntimeWorkspace.Data w × Frame.Raw capacity) :
    bit.get (stepList (gates within ports) state) = bit.get state := by
  rw [gates_step]
  exact (bankSubsystem within ports).full_step_other_read
    (source_total w) (target_total w capacity) bit outside
    (stepList (Bank.gates (w + 1) w)) state

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeNative
