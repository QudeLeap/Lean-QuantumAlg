/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Placement.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Placement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame
import all QuantumAlg.Components.Encoded.BitGates.BinaryLabelEncoding
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement
import all QuantumAlg.Components.Encoded.BitGates.QubitPrimitive
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Parameters
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Layout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Controlled.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Operands
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Multiplier
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Program
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.NativeWord
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Product
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Inactive

/-!
# Actual sparse Horner multiplication on the complete point frame

The native body is the existing sparse Horner program. Its complete physical
placement and semantic grouping are the same certificate. Both multiplier
choices read original quantum words. The caller supplies an actual retained
control lens, whose original wire identity is established by the placement
control interface; no additional control or workspace is synthesized here.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native.SparseClean

noncomputable section

open QuantumAlg.EncodedBit

/-- Which of the two unchanged original quantum words supplies the multiplier bits. -/
inductive Multiplier where
  /-- Read multiplier bits directly from the restored original source. -/
  | source
  /-- Read the separate original third payload selected by the port assignment. -/
  | retained
deriving DecidableEq

/-- Canonical quantum frame of every original capacity-wide point system. -/
abbrev Circuit (capacity : Nat) := UnitaryCircuit AlgorithmGate.model .empty
  (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum

variable (params : Sparse.Parameters) {capacity : Nat}
  (within : Sparse.width params ≤ capacity) (ports : PortAssignment)

/-- The original third field word and the entire actual retained complement. -/
abbrev Saved := Placement.Word (Sparse.width params) × Placement.Rest within ports

/-- The physical binary encoding of the retained multiplier and complete complement. -/
def savedEncoding : BinaryLabelEncoding (Saved params within ports) :=
  .prod (.finIdentity (Sparse.width params)) (Placement.restEncoding within ports)

/-- A numerical multiplier bit on the original independent third payload. -/
def retainedBit (index : Fin (Sparse.width params)) :
    EncodedBit (savedEncoding params within ports) :=
  BinaryLabelEncoding.prodLeftBit (.finIdentity (Sparse.width params))
    (Placement.restEncoding within ports)
    (BinaryLabelEncoding.finIdentityBit (Sparse.width params)
      (WireAddress.littleEndianWire index))

lemma retainedBit_get (state : Saved params within ports) (index : Fin (Sparse.width params)) :
    (retainedBit params within ports index).get state = state.1.val.testBit index.val := by
  change state.1.val.testBit
    (WireAddress.bitIndex (WireAddress.littleEndianWire index)).val = _
  rw [WireAddress.bitIndex_littleEndianWire]

/-- Both choices use actual existing quantum multiplier lenses. -/
def quantumMultiplier : Multiplier → Sparse.Horner.QuantumMultiplier params
    (savedEncoding params within ports)
  | .source => Sparse.Horner.QuantumMultiplier.source params (savedEncoding params within ports)
  | .retained => Sparse.Horner.QuantumMultiplier.retained params
      (savedEncoding params within ports) Prod.fst (retainedBit params within ports)
      (retainedBit_get params within ports)

/-- Lift the caller's actual retained control without adding or replacing a system. -/
def outerBit (outer : EncodedBit (Placement.restEncoding within ports)) :
    EncodedBit (savedEncoding params within ports) :=
  BinaryLabelEncoding.prodRightBit (.finIdentity (Sparse.width params))
    (Placement.restEncoding within ports) outer

private lemma outer_source_ne (outer : EncodedBit (Placement.restEncoding within ports))
    (index : Fin (Sparse.width params)) :
    (Sparse.Horner.operandSavedBit params (savedEncoding params within ports)
      (outerBit params within ports outer)).wire ≠
      (Sparse.Horner.operandSourceBit params (savedEncoding params within ports) index).wire :=
  GateSpec.prodRightBit_wire_ne_prodLeftBit_wire
    (Sparse.ModularAddition.Controlled.selectorEncoding params) (savedEncoding params within ports)
    (outerBit params within ports outer)
    (BinaryLabelEncoding.prodLeftBit (Sparse.ModularAddition.encoding params) (.prod .bool .bool)
      (Sparse.ModularAddition.addendBit params index))

lemma outer_multiplier_ne (outer : EncodedBit (Placement.restEncoding within ports))
    (choice : Multiplier) (index : Fin (Sparse.width params)) :
    (Sparse.Horner.operandSavedBit params (savedEncoding params within ports)
      (outerBit params within ports outer)).wire ≠
      (Sparse.Horner.operandMultiplierBit params (savedEncoding params within ports)
        ((quantumMultiplier params within ports choice).ports index)).wire := by
  cases choice with
  | source => exact outer_source_ne params within ports outer index
  | retained =>
    intro same
    have positions := congrArg Fin.val same
    change (Sparse.ModularAddition.Controlled.selectorEncoding params).width +
        (Sparse.width params + outer.wire.val) =
      (Sparse.ModularAddition.Controlled.selectorEncoding params).width +
        (Sparse.width params - 1 - index.val) at positions
    have bounded := index.isLt
    omega

variable (odd : Sparse.modulus params % 2 = 1)
  (outer : EncodedBit (Placement.restEncoding within ports)) (choice : Multiplier)

/-- Place the complete existing sparse native Horner body on its actual original point wires. -/
def program : Circuit capacity :=
  (Placement.layout within ports).place
    (Sparse.Horner.cleanProgram params odd (savedEncoding params within ports)
      (quantumMultiplier params within ports choice) (outerBit params within ports outer)
      (outer_multiplier_ne params within ports outer choice))

/-- Complete raw action of exactly the same placed body, including every retained system. -/
def step : Frame.Raw capacity → Frame.Raw capacity :=
  (Placement.layout within ports).step
    (Sparse.Horner.cleanStep params odd (savedEncoding params within ports)
      (quantumMultiplier params within ports choice) (outerBit params within ports outer)
      (outer_multiplier_ne params within ports outer choice))

/-- Phase-exact complete-frame semantics follows from the same physical placement. -/
lemma realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (Frame.encoding capacity)
      (program params within ports odd outer choice) environment
      (step params within ports odd outer choice) :=
  (Placement.layout within ports).place_realizes
    (Sparse.Horner.clean_realizes params odd (savedEncoding params within ports)
      (quantumMultiplier params within ports choice) (outerBit params within ports outer)
      (outer_multiplier_ne params within ports outer choice) environment)

lemma eventTrace : (program params within ports odd outer choice).eventTrace =
    (Sparse.Horner.cleanProgram params odd (savedEncoding params within ports)
      (quantumMultiplier params within ports choice) (outerBit params within ports outer)
      (outer_multiplier_ne params within ports outer choice)).eventTrace :=
  (Placement.layout within ports).place_eventTrace _

/-- Complete native tokens, chronological order and ordered physical arguments use this same map. -/
lemma nativeWord : (program params within ports odd outer choice).nativeWord =
    (Sparse.Horner.cleanProgram params odd (savedEncoding params within ports)
      (quantumMultiplier params within ports choice) (outerBit params within ports outer)
      (outer_multiplier_ne params within ports outer choice)).nativeWord.map
        (NativeInstruction.relabel (Placement.layout within ports).nativeAddressMap) :=
  (Placement.layout within ports).place_nativeWord _

/-- Actual canonical multiplication retains the entire original multiplier/complement pair. -/
lemma grouped_product (state : Frame.Raw capacity) (source : Sparse.Word params)
    (canonical : Sparse.Canonical params source) (retained : Saved params within ports)
    (input : (Placement.layout within ports).grouping state =
      ((((source, Sparse.Horner.zeroWord params), false), (false, false)), retained)) :
    (Placement.layout within ports).grouping (step params within ports odd outer choice state) =
      ((((source, Sparse.Horner.productWord params source
        ((quantumMultiplier params within ports choice).value source retained)
        ((outerBit params within ports outer).get retained)), false),
          (false, false)), retained) := by
  change (Placement.layout within ports).grouping
    ((Placement.layout within ports).grouping.symm _) = _
  rw [Equiv.apply_symm_apply, input]
  exact Sparse.Horner.clean_product params odd (savedEncoding params within ports)
    (quantumMultiplier params within ports choice) (outerBit params within ports outer)
    (outer_multiplier_ne params within ports outer choice) source canonical retained

/-- The actual native body retains every unselected original bit under its canonical contract. -/
lemma preserves_outside (state : Frame.Raw capacity) (source : Sparse.Word params)
    (canonical : Sparse.Canonical params source) (retained : Saved params within ports)
    (input : (Placement.layout within ports).grouping state =
      ((((source, Sparse.Horner.zeroWord params), false), (false, false)), retained))
    (observed : EncodedBit (Frame.encoding capacity))
    (outside : observed.wire ∉ Set.range (Placement.subsystem within ports).wires) :
    observed.get (step params within ports odd outer choice state) = observed.get state := by
  apply Placement.retained_observed_same within ports state _ _ observed outside
  exact Eq.trans
    (congrArg (fun data : Placement.Data within ports => data.2.2)
      (grouped_product params within ports odd outer choice state source canonical retained input))
    (congrArg (fun data : Placement.Data within ports => data.2.2) input).symm

/-- A false actual retained control is identity on arbitrary source/multiplier/complement labels. -/
lemma inactive (state : Frame.Raw capacity) (source : Sparse.Word params)
    (retained : Saved params within ports)
    (input : (Placement.layout within ports).grouping state =
      ((((source, Sparse.Horner.zeroWord params), false), (false, false)), retained))
    (disabled : (outerBit params within ports outer).get retained = false) :
    step params within ports odd outer choice state = state := by
  apply (Placement.layout within ports).grouping.injective
  change (Placement.layout within ports).grouping
    ((Placement.layout within ports).grouping.symm _) = _
  rw [Equiv.apply_symm_apply, input]
  exact Sparse.Horner.clean_inactive params odd (savedEncoding params within ports)
    (quantumMultiplier params within ports choice) (outerBit params within ports outer)
    (outer_multiplier_ne params within ports outer choice) source retained disabled

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native.SparseClean
