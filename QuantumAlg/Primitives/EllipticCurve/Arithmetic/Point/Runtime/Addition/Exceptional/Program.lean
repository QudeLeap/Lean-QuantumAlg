/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Exceptional.Preservation
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.WireBit

/-!
# The actual runtime E-and-not-N controlled modular sum

Two original negative-control gate words surround the same native padded
modular addition. Static wire placement makes its outer control the actual
saved-history latch and preserves original E, N and W. The real guard is
uncomputed afterward, including when the input latch is arbitrary; correct
E-and-not-N selection additionally uses the zero value produced at entry.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition

namespace Exceptional

noncomputable section

open EncodedBit

variable (w : Nat) (positive : 0 < w) (ports : PortAssignment)

/-- Route the original outer addition control to the actual separate saved-history position. -/
def relocation : FullPlacement (RuntimeWorkspace.prefixEncoding w (w + 1))
    (RuntimeWorkspace.prefixEncoding w (w + 1)) :=
  FullPlacement.ofWires _ _ (RuntimeNative.target_total w (w + 1))
    (RuntimeNative.target_total w (w + 1))
    (Equiv.swap (enable w).wire (latch w positive).wire)

private lemma relocation_enable : (relocation w positive).placeBit (enable w) =
    latch w positive := by
  apply EncodedBit.eq_of_wire_eq
  exact (FullPlacement.ofWires_placeBit_wire _ _ _ _ _ _).trans
    (Equiv.swap_apply_left _ _)

private lemma relocation_latch : (relocation w positive).placeBit (latch w positive) =
    enable w := by
  apply EncodedBit.eq_of_wire_eq
  exact (FullPlacement.ofWires_placeBit_wire _ _ _ _ _ _).trans
    (Equiv.swap_apply_right _ _)

private lemma relocation_normal : (relocation w positive).placeBit (normal w) = normal w := by
  apply EncodedBit.eq_of_wire_eq
  exact (FullPlacement.ofWires_placeBit_wire _ _ _ _ _ _).trans
    (Equiv.swap_apply_of_ne_of_ne (enable_normal_ne w).symm
      (latch_frame_ne w positive (Frame.normalBit (w + 1))).symm)

/-- Full-label action of the same padded sum after its actual control-wire placement. -/
def bodyStep : RuntimeWorkspace.Data w × Frame.Raw (w + 1) →
    RuntimeWorkspace.Data w × Frame.Raw (w + 1) :=
  (relocation w positive).step (RuntimeAddition.step w ports)

private lemma placed_preserves {Data : Type} {encoding : BinaryLabelEncoding Data}
    (layout : FullPlacement encoding encoding) (action : Data → Data)
    (source target : EncodedBit encoding) (same : layout.placeBit source = target)
    (retained : ∀ state, source.get (action state) = source.get state) (state : Data) :
    target.get (layout.step action state) = target.get state := by
  rw [← same]
  change source.get (layout.grouping (layout.grouping.symm
    (action (layout.grouping state)))) = source.get (layout.grouping state)
  rw [Equiv.apply_symm_apply]
  exact retained _

/-- The routed source control is restored by every native arithmetic input. -/
lemma body_latch (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (latch w positive).get (bodyStep w positive ports state) = (latch w positive).get state :=
  placed_preserves (relocation w positive) (RuntimeAddition.step w ports)
    (enable w) (latch w positive) (relocation_enable w positive)
    (control_preserved w ports) state

/-- The old E value is retained in the original arithmetic complement, not overwritten. -/
lemma body_enable (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (enable w).get (bodyStep w positive ports state) = (enable w).get state :=
  placed_preserves (relocation w positive) (RuntimeAddition.step w ports)
    (latch w positive) (enable w) (relocation_latch w positive)
    (ordinary_latch w positive ports) state

/-- N remains the original quantum control throughout the same native sum. -/
lemma body_normal (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (normal w).get (bodyStep w positive ports state) = (normal w).get state :=
  placed_preserves (relocation w positive) (RuntimeAddition.step w ports)
    (normal w) (normal w) (relocation_normal w positive) (ordinary_normal w ports) state

/-- No operation occurs in the actual native body when its real routed latch is zero. -/
private lemma body_inactive (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1))
    (zero : (latch w positive).get state = false) : bodyStep w positive ports state = state := by
  have actual : (enable w).get ((relocation w positive).grouping state) = false := by
    change ((relocation w positive).placeBit (enable w)).get state = false
    rw [relocation_enable]
    exact zero
  unfold bodyStep FullPlacement.step
  rw [inactive_of_original w ports _ actual, Equiv.symm_apply_apply]

/-- The actual three-stage word computes, uses, and uncomputes the same quantum conjunction. -/
def program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (RuntimeWorkspace.prefixEncoding w (w + 1)).width).toQuantum :=
  (GateSpec.programList (QubitLayout.canonical _) .empty (guard w positive)).seq
    (((relocation w positive).place (RuntimeAddition.program w ports)).seq
      (GateSpec.programList (QubitLayout.canonical _) .empty (guard w positive)))

/-- Every original coordinate remains part of this complete chronological action. -/
def step (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :=
  GateSpec.stepList (guard w positive)
    (bodyStep w positive ports (GateSpec.stepList (guard w positive) state))

/-- Exact full-label realization includes both physical guards and the routed native addition. -/
lemma realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (RuntimeWorkspace.prefixEncoding w (w + 1))
      (program w positive ports) environment (step w positive ports) :=
  (GateSpec.realizesList (QubitLayout.canonical _) .empty (guard w positive) environment).seq
    (((relocation w positive).place_realizes (RuntimeAddition.realizes w ports environment)).seq
      (GateSpec.realizesList (QubitLayout.canonical _) .empty (guard w positive) environment))

/-- The same saved-history position is restored after every complete guard/body/guard call. -/
lemma latch_restored (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (latch w positive).get (step w positive ports state) = (latch w positive).get state := by
  rw [step, guard_latch, body_latch, guard_latch, body_enable, guard_enable,
    body_normal, guard_normal]
  cases (latch w positive).get state <;>
    cases (enable w).get state && !(normal w).get state <;> rfl

/-- Each complete call retains the zero guard value produced by the actual loaded workspace. -/
lemma latch_loaded_restored (modulus : Fin (2 ^ (w + 1))) (point : Frame.Raw (w + 1)) :
    (latch w positive).get
      (step w positive ports (RuntimeWorkspace.withModulus w modulus, point)) = false :=
  (latch_restored w positive ports _).trans (latch_loaded w positive modulus point)

/-- An unselected actual conjunction acts as identity on arbitrary payloads at the loaded entry. -/
lemma loaded_inactive (modulus : Fin (2 ^ (w + 1))) (point : Frame.Raw (w + 1))
    (disabled : ((Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get point &&
      !(Frame.normalBit (w + 1)).get point) = false) :
    step w positive ports (RuntimeWorkspace.withModulus w modulus, point) =
      (RuntimeWorkspace.withModulus w modulus, point) := by
  let state := (RuntimeWorkspace.withModulus w modulus, point)
  have first : GateSpec.stepList (guard w positive) state = state := by
    rw [guard_step]
    change (if (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get point &&
      !(Frame.normalBit (w + 1)).get point then _ else _) = _
    simp only [disabled, Bool.false_eq_true, ite_false]
  unfold step
  rw [first, body_inactive w positive ports state (latch_loaded w positive modulus point), first]

/-- The complete native word charges both guards in their original order around the real sum. -/
lemma eventTrace :
    (program w positive ports).eventTrace =
      [.gate .singleQubit, .gate .toffoli, .gate .singleQubit] ++
        ((MAU.ModularAddition.RuntimeModulus.Controlled.program (w + 1)).eventTrace ++
          [.gate .singleQubit, .gate .toffoli, .gate .singleQubit]) := by
  simp only [program, UnitaryCircuit.seq_eventTrace, GateSpec.programList_eventTrace,
    FullPlacement.place_eventTrace, RuntimeAddition.eventTrace, guard_events]

end

end Exceptional

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition
