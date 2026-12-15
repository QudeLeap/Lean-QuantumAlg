/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Body
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Reuse.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Load.Restoration
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Matrix

/-!
# Exact native-word matrices on the complete original runtime bank

These equalities compare two actual unitary representations of the same
fixed instruction list. Every basis label of the workspace, intrinsic source,
unused capacity and window suffix remains present. No initialization or
source-value condition is used, and no classical value constructs a circuit.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Runtime

noncomputable section

open QuantumAlg EncodedBit GateSpec BinaryLabelEncoding
open MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

/-- The original resident orientation and N placement lift every actual selected source gate. -/
lemma normalCoreAt_source_realizes (width : Nat)
    (instructions : List (GateSpec (MAU.Inversion.SharedEEA.encoding width)))
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (Frame.encoding width)
      (normalCoreAt width (ControlledSourceWord.program width instructions)) environment
      (normalStep width instructions) := by
  have selected := ControlledSourceWord.program_realizes width instructions environment
  have retained := UnitaryCircuit.Realizes.onBinaryPrefix
    (right := ControlledResidentFrame.savedEncoding width) selected
  have oriented := (ControlledResidentFrame.layout width).place_realizes retained
  have actual := (ControlledResidentNormal.layout width).place_realizes oriented
  change UnitaryCircuit.Realizes (Frame.encoding width)
    (normalCoreAt width (ControlledSourceWord.program width instructions)) environment
    (normalStep width instructions) at actual
  exact actual

private lemma capacity_core_realizes {width capacity : Nat} (within : width ≤ capacity)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Frame.encoding width).width).toQuantum)
    (action : Frame.Raw width → Frame.Raw width)
    (environment : OracleModel.empty.Interpretation)
    (actual : UnitaryCircuit.Realizes (Frame.encoding width) body environment action) :
    UnitaryCircuit.Realizes (Frame.encoding capacity) (place within body) environment
      (fun state => assemble within (action (source within state)) (complement within state)) := by
  have retained := UnitaryCircuit.Realizes.onBinaryPrefix
    (right := finIdentity (subsystem within).complementWidth) actual
  have placed := (full within).place_realizes retained
  change UnitaryCircuit.Realizes (Frame.encoding capacity) (place within body) environment
    (fun state => assemble within (action (source within state))
      (complement within state)) at placed
  exact placed

private lemma bank_core_realizes {w width : Nat} (within : width ≤ w + 1)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Frame.encoding width).width).toQuantum)
    (action : Frame.Raw width → Frame.Raw width)
    (environment : OracleModel.empty.Interpretation)
    (actual : UnitaryCircuit.Realizes (Frame.encoding width) body environment action) :
    UnitaryCircuit.Realizes (RuntimeBank.prefixEncoding w) (bankCore within body) environment
      (fun state => (state.1, (assemble within (action (source within state.2.1))
        (complement within state.2.1), state.2.2))) := by
  have intrinsic := capacity_core_realizes within body action environment actual
  have suffix := UnitaryCircuit.Realizes.onBinaryPrefix
    (right := RuntimeBank.suffixEncoding w) intrinsic
  have complete := UnitaryCircuit.Realizes.onBinarySuffix
    (left := RuntimeWorkspace.encoding w) suffix
  change UnitaryCircuit.Realizes (RuntimeBank.prefixEncoding w) (bankCore within body) environment
    (fun state => (state.1, (assemble within (action (source within state.2.1))
      (complement within state.2.1), state.2.2))) at complete
  exact complete

/-- Normal's literal full-bank gates equal its original complete physical unitary placement. -/
lemma normal_bankWord_matrix {w width : Nat} (within : width ≤ w + 1)
    (instructions : List (GateSpec (MAU.Inversion.SharedEEA.encoding width)))
    (environment : OracleModel.empty.Interpretation) :
    (programList (QubitLayout.canonical _) .empty (bankWord within instructions)).matrix
        environment =
      (bankCore within (normalCoreAt width
        (ControlledSourceWord.program width instructions))).matrix environment := by
  have emitted := (bankWord_realizes within instructions environment).congrStep
    (bankWord_step within instructions)
  have placed := bank_core_realizes within
    (normalCoreAt width (ControlledSourceWord.program width instructions))
    (normalStep width instructions) environment
    (normalCoreAt_source_realizes width instructions environment)
  exact PermutationParallel.matrix_eq_of_realizes (bank_encoding_total w)
    (QubitLayout.canonical _) .empty _ _ _ environment emitted placed

/-- Genuine Reuse is applied before capacity injection, with both outside complements retained. -/
lemma reuse_bankWord_matrix {w width : Nat} (within : width ≤ w + 1)
    (instructions : List (GateSpec (MAU.Inversion.SharedEEA.encoding width)))
    (environment : OracleModel.empty.Interpretation) :
    (programList (QubitLayout.canonical _) .empty (Reuse.bankWord within instructions)).matrix
        environment =
      (bankCore within ((ControlledResidentReuse.layout width).place
        (normalCoreAt width (ControlledSourceWord.program width instructions)))).matrix
          environment := by
  have intrinsic := (ControlledResidentReuse.layout width).place_realizes
    (normalCoreAt_source_realizes width instructions environment)
  change UnitaryCircuit.Realizes (Frame.encoding width)
    ((ControlledResidentReuse.layout width).place
      (normalCoreAt width (ControlledSourceWord.program width instructions))) environment
    (Reuse.intrinsicStep width instructions) at intrinsic
  have emitted := (GateSpec.realizesList (QubitLayout.canonical _) .empty
    (Reuse.bankWord within instructions) environment).congrStep
      (Reuse.bankWord_step within instructions)
  have placed := bank_core_realizes within
    ((ControlledResidentReuse.layout width).place
      (normalCoreAt width (ControlledSourceWord.program width instructions)))
    (Reuse.intrinsicStep width instructions) environment intrinsic
  exact PermutationParallel.matrix_eq_of_realizes (bank_encoding_total w)
    (QubitLayout.canonical _) .empty _ _ _ environment emitted placed

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Runtime
