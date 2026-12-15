/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Source.Matrix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Output.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Load
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Reuse.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Native.BankMatrix
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Forward
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Fold.Program.Gates
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Output.Correction.Gates
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Initial.PortProgram
import all QuantumAlg.Components.Encoded.BitGates.Parallel
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement
import all QuantumAlg.Core.Base.Layout.Quantum.Embedding.Composition
import all QuantumAlg.Core.Base.Gate.Unitary.Reindex

/-!
# Six original EEA factors on the complete physical bank

The original symbolic cycle iteration remains intact. The complete retained
clock decoder follows those cycles inside the existing pure core. Both
physical roles preserve the original load, Fold, length, correction and
unload words. Reversal takes the adjoint of this full operator equality;
no classical record, source read or state-preparation premise is reversed.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole

noncomputable section

open Execution EncodedBit GateSpec
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

private lemma matrix_product_congr {register : Register}
    {first first' second second' : UnitaryOperator register}
    (left : first = first') (right : second = second') :
    first * second = first' * second' :=
  congrArg₂ (fun a b : UnitaryOperator register => a * b) left right

private lemma native_word_matrix_congr {w : Nat} {ctx : RuntimeCtx .quantum}
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires) (environment : OracleModel.empty.Interpretation)
    {first second : List (GateSpec (RuntimeBank.prefixEncoding w))} (equal : first = second) :
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires first).matrix environment =
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires second).matrix environment :=
  congrArg (fun gates : List (GateSpec (RuntimeBank.prefixEncoding w)) =>
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires gates).matrix environment) equal

private lemma controlled_source_append_matrix (width : Nat)
    (first second : List (GateSpec (SharedEEA.encoding width)))
    (environment : OracleModel.empty.Interpretation) :
    (ControlledSourceWord.program width (first ++ second)).matrix environment =
      (ControlledSourceWord.program width second).matrix environment *
        (ControlledSourceWord.program width first).matrix environment := by
  unfold ControlledSourceWord.program
  rw [Runtime.selected_append]
  exact gateSpec_programList_append_matrix (QubitLayout.canonical _) .empty _ _ environment

private lemma controlled_original_factors (modulus : Nat) (nontrivial : 1 < modulus)
    (environment : OracleModel.empty.Interpretation) :
    (ControlledParallel.program modulus nontrivial).matrix environment =
      (ControlledCompletion.unloadProgram modulus).matrix environment *
        (ControlledSourceWord.program modulus.size (OutputCorrection.gates modulus)).matrix
          environment *
        (pairedCore modulus.size
          (PredicateLayout.modulus_length_width modulus nontrivial)).matrix environment *
        (ControlledSourceWord.program modulus.size
          (InitialLengthWrite.gates modulus.size)).matrix environment *
        (ControlledSourceWord.program modulus.size (FoldProgram.gates modulus)).matrix
          environment *
        (ControlledInitialization.loadProgram modulus).matrix environment := by
  simp only [ControlledParallel.program, ControlledInitialization.program,
    ControlledInitialization.gates, ControlledCompletion.program, ControlledCompletion.gates,
    UnitaryCircuit.seq_matrix, controlled_source_append_matrix, pairedCore, mul_assoc]

private lemma canonical_prefix_matrix (sourceWidth suffixWidth : Nat)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical sourceWidth).toQuantum)
    (environment : OracleModel.empty.Interpretation) :
    (UnitaryCircuit.onBinaryPrefix suffixWidth body).matrix environment =
      @QuantumLayout.Embedding.liftOperator sourceWidth (sourceWidth + suffixWidth)
        (QubitLayout.canonical sourceWidth).toQuantum
        (QubitLayout.canonical (sourceWidth + suffixWidth)).toQuantum
        (UnitaryCircuit.binaryPrefixEmbedding sourceWidth suffixWidth)
        (body.matrix environment) := by
  rfl

private lemma canonical_suffix_matrix (prefixWidth sourceWidth : Nat)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical sourceWidth).toQuantum)
    (environment : OracleModel.empty.Interpretation) :
    (UnitaryCircuit.onBinarySuffix prefixWidth body).matrix environment =
      @QuantumLayout.Embedding.liftOperator sourceWidth (prefixWidth + sourceWidth)
        ((QubitLayout.canonical sourceWidth).toQuantum.relabel
          (UnitaryCircuit.binarySuffixShift prefixWidth))
        (QubitLayout.canonical (prefixWidth + sourceWidth)).toQuantum
        (UnitaryCircuit.binarySuffixEmbedding prefixWidth sourceWidth)
        (body.matrix environment) := by
  exact (UnitaryCircuit.embed_matrix
    (UnitaryCircuit.binarySuffixEmbedding prefixWidth sourceWidth)
    (body.relabel (UnitaryCircuit.binarySuffixShift prefixWidth)) environment).trans
      (congrArg
        (@QuantumLayout.Embedding.liftOperator sourceWidth (prefixWidth + sourceWidth)
          ((QubitLayout.canonical sourceWidth).toQuantum.relabel
            (UnitaryCircuit.binarySuffixShift prefixWidth))
          (QubitLayout.canonical (prefixWidth + sourceWidth)).toQuantum
          (UnitaryCircuit.binarySuffixEmbedding prefixWidth sourceWidth))
        (UnitaryCircuit.relabel_matrix body (UnitaryCircuit.binarySuffixShift prefixWidth)
          environment))

private def prefixOperator (sourceWidth suffixWidth : Nat)
    (operator : UnitaryOperator (QubitLayout.canonical sourceWidth).toQuantum.register) :
    UnitaryOperator (QubitLayout.canonical (sourceWidth + suffixWidth)).toQuantum.register :=
  @QuantumLayout.Embedding.liftOperator sourceWidth (sourceWidth + suffixWidth)
    (QubitLayout.canonical sourceWidth).toQuantum
    (QubitLayout.canonical (sourceWidth + suffixWidth)).toQuantum
    (UnitaryCircuit.binaryPrefixEmbedding sourceWidth suffixWidth) operator

private lemma prefixOperator_mul (sourceWidth suffixWidth : Nat)
    (first second : UnitaryOperator (QubitLayout.canonical sourceWidth).toQuantum.register) :
    prefixOperator sourceWidth suffixWidth (first * second) =
      prefixOperator sourceWidth suffixWidth first *
        prefixOperator sourceWidth suffixWidth second :=
  QuantumLayout.Embedding.embedding_lift_mul
    (UnitaryCircuit.binaryPrefixEmbedding sourceWidth suffixWidth) first second

private def suffixOperator (prefixWidth sourceWidth : Nat)
    (operator : UnitaryOperator (QubitLayout.canonical sourceWidth).toQuantum.register) :
    UnitaryOperator (QubitLayout.canonical (prefixWidth + sourceWidth)).toQuantum.register :=
  @QuantumLayout.Embedding.liftOperator sourceWidth (prefixWidth + sourceWidth)
    ((QubitLayout.canonical sourceWidth).toQuantum.relabel
      (UnitaryCircuit.binarySuffixShift prefixWidth))
    (QubitLayout.canonical (prefixWidth + sourceWidth)).toQuantum
    (UnitaryCircuit.binarySuffixEmbedding prefixWidth sourceWidth) operator

private lemma suffixOperator_mul (prefixWidth sourceWidth : Nat)
    (first second : UnitaryOperator (QubitLayout.canonical sourceWidth).toQuantum.register) :
    suffixOperator prefixWidth sourceWidth (first * second) =
      suffixOperator prefixWidth sourceWidth first *
        suffixOperator prefixWidth sourceWidth second :=
  QuantumLayout.Embedding.embedding_lift_mul
    (UnitaryCircuit.binarySuffixEmbedding prefixWidth sourceWidth) first second

private def fullOperator {Source Target : Type} {source : BinaryLabelEncoding Source}
    {target : BinaryLabelEncoding Target} (placement : FullPlacement source target)
    (operator : UnitaryOperator (QubitLayout.canonical source.width).toQuantum.register) :
    UnitaryOperator (QubitLayout.canonical target.width).toQuantum.register :=
  UnitaryCircuit.operatorAt (QubitLayout.canonical source.width).toQuantum
    (QubitLayout.canonical target.width).toQuantum placement.position placement.dimensions operator

private lemma fullOperator_mul {Source Target : Type} {source : BinaryLabelEncoding Source}
    {target : BinaryLabelEncoding Target} (placement : FullPlacement source target)
    (first second : UnitaryOperator (QubitLayout.canonical source.width).toQuantum.register) :
    fullOperator placement (first * second) =
      fullOperator placement first * fullOperator placement second := by
  unfold fullOperator UnitaryCircuit.operatorAt
  rw [UnitaryOperator.unitaryOperator_reindex_mul,
    QuantumLayout.Embedding.embedding_lift_mul]

private lemma fullPlacement_matrix {Source Target : Type} {source : BinaryLabelEncoding Source}
    {target : BinaryLabelEncoding Target} (placement : FullPlacement source target)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical source.width).toQuantum)
    (environment : OracleModel.empty.Interpretation) :
    (placement.place body).matrix environment =
      fullOperator placement (body.matrix environment) :=
  UnitaryCircuit.placeAt_matrix (QubitLayout.canonical source.width).toQuantum
    (QubitLayout.canonical target.width).toQuantum placement.position placement.dimensions
    body environment

private def normalOperator (width : Nat)
    (operator : UnitaryOperator
      (QubitLayout.canonical (ControlledFrame.encoding width).width).toQuantum.register) :
    UnitaryOperator (QubitLayout.canonical (Frame.encoding width).width).toQuantum.register :=
  fullOperator (ControlledResidentNormal.layout width)
    (fullOperator (ControlledResidentFrame.layout width)
      (prefixOperator (ControlledFrame.encoding width).width
        (ControlledResidentFrame.savedEncoding width).width operator))

private lemma normalOperator_mul (width : Nat)
    (first second : UnitaryOperator
      (QubitLayout.canonical (ControlledFrame.encoding width).width).toQuantum.register) :
    normalOperator width (first * second) =
      normalOperator width first * normalOperator width second := by
  have padded := prefixOperator_mul (ControlledFrame.encoding width).width
    (ControlledResidentFrame.savedEncoding width).width first second
  have oriented := fullOperator_mul (ControlledResidentFrame.layout width)
    (prefixOperator (ControlledFrame.encoding width).width
      (ControlledResidentFrame.savedEncoding width).width first)
    (prefixOperator (ControlledFrame.encoding width).width
      (ControlledResidentFrame.savedEncoding width).width second)
  have placed := fullOperator_mul (ControlledResidentNormal.layout width)
    (fullOperator (ControlledResidentFrame.layout width)
      (prefixOperator (ControlledFrame.encoding width).width
        (ControlledResidentFrame.savedEncoding width).width first))
    (fullOperator (ControlledResidentFrame.layout width)
      (prefixOperator (ControlledFrame.encoding width).width
        (ControlledResidentFrame.savedEncoding width).width second))
  exact (congrArg (fun operator => fullOperator (ControlledResidentNormal.layout width)
      (fullOperator (ControlledResidentFrame.layout width) operator)) padded).trans
    ((congrArg (fullOperator (ControlledResidentNormal.layout width)) oriented).trans placed)

private lemma normalCoreAt_matrix (width : Nat)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (ControlledFrame.encoding width).width).toQuantum)
    (environment : OracleModel.empty.Interpretation) :
    (normalCoreAt width body).matrix environment =
      normalOperator width (body.matrix environment) := by
  have padded := canonical_prefix_matrix (ControlledFrame.encoding width).width
    (ControlledResidentFrame.savedEncoding width).width body environment
  have oriented := fullPlacement_matrix (ControlledResidentFrame.layout width)
    (UnitaryCircuit.onBinaryPrefix (ControlledResidentFrame.savedEncoding width).width body)
    environment
  have placed := fullPlacement_matrix (ControlledResidentNormal.layout width)
    ((ControlledResidentFrame.layout width).place
      (UnitaryCircuit.onBinaryPrefix (ControlledResidentFrame.savedEncoding width).width body))
    environment
  exact placed.trans
    (congrArg (fullOperator (ControlledResidentNormal.layout width))
      (oriented.trans (congrArg (fullOperator (ControlledResidentFrame.layout width)) padded)))

private def capacityOperator {w width : Nat} (within : width ≤ w + 1)
    (operator : UnitaryOperator
      (QubitLayout.canonical (Frame.encoding width).width).toQuantum.register) :
    UnitaryOperator (QubitLayout.canonical (Frame.encoding (w + 1)).width).toQuantum.register :=
  fullOperator (ControlledResidentWidthPlacement.full within)
    (prefixOperator (Frame.encoding width).width
      (ControlledResidentWidthPlacement.subsystem within).complementWidth operator)

private lemma capacityOperator_mul {w width : Nat} (within : width ≤ w + 1)
    (first second : UnitaryOperator
      (QubitLayout.canonical (Frame.encoding width).width).toQuantum.register) :
    capacityOperator within (first * second) =
      capacityOperator within first * capacityOperator within second := by
  have padded := prefixOperator_mul (Frame.encoding width).width
    (ControlledResidentWidthPlacement.subsystem within).complementWidth first second
  have placed := fullOperator_mul (ControlledResidentWidthPlacement.full within)
    (prefixOperator (Frame.encoding width).width
      (ControlledResidentWidthPlacement.subsystem within).complementWidth first)
    (prefixOperator (Frame.encoding width).width
      (ControlledResidentWidthPlacement.subsystem within).complementWidth second)
  exact (congrArg (fullOperator (ControlledResidentWidthPlacement.full within)) padded).trans
    placed

private lemma capacityPlacement_matrix {w width : Nat} (within : width ≤ w + 1)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Frame.encoding width).width).toQuantum)
    (environment : OracleModel.empty.Interpretation) :
    (ControlledResidentWidthPlacement.place within body).matrix environment =
      capacityOperator within (body.matrix environment) := by
  have padded := canonical_prefix_matrix (Frame.encoding width).width
    (ControlledResidentWidthPlacement.subsystem within).complementWidth body environment
  have placed := fullPlacement_matrix (ControlledResidentWidthPlacement.full within)
    (UnitaryCircuit.onBinaryPrefix
      (ControlledResidentWidthPlacement.subsystem within).complementWidth body) environment
  exact placed.trans
    (congrArg (fullOperator (ControlledResidentWidthPlacement.full within)) padded)

private def bankOperator {w width : Nat} (within : width ≤ w + 1)
    (operator : UnitaryOperator
      (QubitLayout.canonical (Frame.encoding width).width).toQuantum.register) :
    UnitaryOperator
      (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.register :=
  suffixOperator (RuntimeWorkspace.encoding w).width
    ((Frame.encoding (w + 1)).width + (RuntimeBank.suffixEncoding w).width)
    (prefixOperator (Frame.encoding (w + 1)).width (RuntimeBank.suffixEncoding w).width
      (capacityOperator within operator))

private lemma bankOperator_mul {w width : Nat} (within : width ≤ w + 1)
    (first second : UnitaryOperator
      (QubitLayout.canonical (Frame.encoding width).width).toQuantum.register) :
    bankOperator within (first * second) =
      bankOperator within first * bankOperator within second := by
  have capacity := capacityOperator_mul within first second
  have padded := prefixOperator_mul (Frame.encoding (w + 1)).width
    (RuntimeBank.suffixEncoding w).width (capacityOperator within first)
    (capacityOperator within second)
  have shifted := suffixOperator_mul (RuntimeWorkspace.encoding w).width
    ((Frame.encoding (w + 1)).width + (RuntimeBank.suffixEncoding w).width)
    (prefixOperator (Frame.encoding (w + 1)).width (RuntimeBank.suffixEncoding w).width
      (capacityOperator within first))
    (prefixOperator (Frame.encoding (w + 1)).width (RuntimeBank.suffixEncoding w).width
      (capacityOperator within second))
  exact (congrArg (fun operator =>
      suffixOperator (RuntimeWorkspace.encoding w).width
        ((Frame.encoding (w + 1)).width + (RuntimeBank.suffixEncoding w).width)
        (prefixOperator (Frame.encoding (w + 1)).width
          (RuntimeBank.suffixEncoding w).width operator)) capacity).trans
    ((congrArg (suffixOperator (RuntimeWorkspace.encoding w).width
      ((Frame.encoding (w + 1)).width + (RuntimeBank.suffixEncoding w).width)) padded).trans
        shifted)

private lemma bankCore_matrix {w width : Nat} (within : width ≤ w + 1)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Frame.encoding width).width).toQuantum)
    (environment : OracleModel.empty.Interpretation) :
    (bankCore within body).matrix environment = bankOperator within (body.matrix environment) := by
  have capacity := capacityPlacement_matrix within body environment
  have padded := canonical_prefix_matrix (Frame.encoding (w + 1)).width
    (RuntimeBank.suffixEncoding w).width
    (ControlledResidentWidthPlacement.place within body) environment
  have shifted := canonical_suffix_matrix (RuntimeWorkspace.encoding w).width
    ((Frame.encoding (w + 1)).width + (RuntimeBank.suffixEncoding w).width)
    (UnitaryCircuit.onBinaryPrefix (RuntimeBank.suffixEncoding w).width
      (ControlledResidentWidthPlacement.place within body)) environment
  exact shifted.trans
    (congrArg (suffixOperator (RuntimeWorkspace.encoding w).width
      ((Frame.encoding (w + 1)).width + (RuntimeBank.suffixEncoding w).width))
      (padded.trans (congrArg (prefixOperator (Frame.encoding (w + 1)).width
        (RuntimeBank.suffixEncoding w).width) capacity)))

private def physicalOperator {w width : Nat} {ctx : RuntimeCtx .quantum}
    (role : FoldPlacement.Role) (within : width ≤ w + 1)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (operator : UnitaryOperator
      (QubitLayout.canonical (ControlledFrame.encoding width).width).toQuantum.register) :
    UnitaryOperator ctx.register :=
  UnitaryOperator.reindex
    (basisOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
      ctx.quantumLayout sameWires)
    (bankOperator within (match role with
      | .normal => normalOperator width operator
      | .reuse => fullOperator (ControlledResidentReuse.layout width)
          (normalOperator width operator)))

private lemma role_operator_mul (role : FoldPlacement.Role) (width : Nat)
    (first second : UnitaryOperator
      (QubitLayout.canonical (ControlledFrame.encoding width).width).toQuantum.register) :
    let chosen : UnitaryOperator
        (QubitLayout.canonical (ControlledFrame.encoding width).width).toQuantum.register →
        UnitaryOperator (QubitLayout.canonical (Frame.encoding width).width).toQuantum.register :=
      fun operator => match role with
        | .normal => normalOperator width operator
        | .reuse => fullOperator (ControlledResidentReuse.layout width)
            (normalOperator width operator)
    chosen (first * second) = chosen first * chosen second := by
  cases role with
  | normal => exact normalOperator_mul width first second
  | reuse =>
      have intrinsic := congrArg (fullOperator (ControlledResidentReuse.layout width))
        (normalOperator_mul width first second)
      have placed := fullOperator_mul (ControlledResidentReuse.layout width)
        (normalOperator width first) (normalOperator width second)
      have result := intrinsic.trans placed
      exact result

private lemma bank_reindex_mul {w width : Nat} {ctx : RuntimeCtx .quantum}
    (within : width ≤ w + 1)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (first second : UnitaryOperator
      (QubitLayout.canonical (Frame.encoding width).width).toQuantum.register) :
    let placed := fun operator : UnitaryOperator
        (QubitLayout.canonical (Frame.encoding width).width).toQuantum.register =>
      UnitaryOperator.reindex (S := ctx.register)
        (basisOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
          ctx.quantumLayout sameWires) (bankOperator within operator)
    placed (first * second) = placed first * placed second := by
  have bank := bankOperator_mul within first second
  have moved := congrArg (UnitaryOperator.reindex (S := ctx.register)
    (basisOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
      ctx.quantumLayout sameWires)) bank
  have placed := UnitaryOperator.unitaryOperator_reindex_mul
    (R := (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.register)
    (S := ctx.register)
    (basisOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
      ctx.quantumLayout sameWires) (bankOperator within first) (bankOperator within second)
  have result := moved.trans placed
  exact result

private lemma physicalOperator_mul {w width : Nat} {ctx : RuntimeCtx .quantum}
    (role : FoldPlacement.Role) (within : width ≤ w + 1)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (first second : UnitaryOperator
      (QubitLayout.canonical (ControlledFrame.encoding width).width).toQuantum.register) :
    physicalOperator role within sameWires (first * second) =
      physicalOperator role within sameWires first *
        physicalOperator role within sameWires second := by
  let chosen : UnitaryOperator
      (QubitLayout.canonical (ControlledFrame.encoding width).width).toQuantum.register →
      UnitaryOperator (QubitLayout.canonical (Frame.encoding width).width).toQuantum.register :=
    fun operator => match role with
      | .normal => normalOperator width operator
      | .reuse => fullOperator (ControlledResidentReuse.layout width)
          (normalOperator width operator)
  have intrinsic : chosen (first * second) = chosen first * chosen second :=
    role_operator_mul role width first second
  have moved := congrArg (fun operator : UnitaryOperator
      (QubitLayout.canonical (Frame.encoding width).width).toQuantum.register =>
    UnitaryOperator.reindex (S := ctx.register)
      (basisOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
        ctx.quantumLayout sameWires) (bankOperator within operator)) intrinsic
  have placed := bank_reindex_mul within sameWires (chosen first) (chosen second)
  have result := moved.trans placed
  exact result

private lemma physical_matrix {w width : Nat} {ctx : RuntimeCtx .quantum}
    (role : FoldPlacement.Role) (within : width ≤ w + 1)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (ControlledFrame.encoding width).width).toQuantum)
    (environment : OracleModel.empty.Interpretation) :
    (unitaryOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
      ctx.quantumLayout sameWires (bankCore within (match role with
        | .normal => normalCoreAt width body
        | .reuse => (ControlledResidentReuse.layout width).place (normalCoreAt width body)))).matrix
          environment = physicalOperator role within sameWires (body.matrix environment) := by
  let chosenBody : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Frame.encoding width).width).toQuantum :=
    match role with
    | .normal => normalCoreAt width body
    | .reuse => (ControlledResidentReuse.layout width).place (normalCoreAt width body)
  let chosenOperator : UnitaryOperator
      (QubitLayout.canonical (Frame.encoding width).width).toQuantum.register :=
    match role with
    | .normal => normalOperator width (body.matrix environment)
    | .reuse => fullOperator (ControlledResidentReuse.layout width)
        (normalOperator width (body.matrix environment))
  have roleMatrix : chosenBody.matrix environment = chosenOperator := by
    cases role
    · exact normalCoreAt_matrix width body environment
    · exact (fullPlacement_matrix (ControlledResidentReuse.layout width)
        (normalCoreAt width body) environment).trans
          (congrArg (fullOperator (ControlledResidentReuse.layout width))
            (normalCoreAt_matrix width body environment))
  have bank := bankCore_matrix within chosenBody environment
  have wires := unitaryOfEqualWires_matrix
    (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
    ctx.quantumLayout sameWires environment (bankCore within chosenBody)
  have selected := congrArg (bankOperator within) roleMatrix
  have carried := bank.trans selected
  have transported := congrArg (UnitaryOperator.reindex (S := ctx.register)
    (basisOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
      ctx.quantumLayout sameWires)) carried
  have result := wires.trans transported
  exact result

private lemma physical_six_factors {w width : Nat} {ctx : RuntimeCtx .quantum}
    (role : FoldPlacement.Role) (within : width ≤ w + 1)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (original main folded length core output unload : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (ControlledFrame.encoding width).width).toQuantum)
    (environment : OracleModel.empty.Interpretation)
    (factorization : original.matrix environment = unload.matrix environment *
      output.matrix environment * core.matrix environment * length.matrix environment *
      folded.matrix environment * main.matrix environment) :
    let placed := fun body : UnitaryCircuit AlgorithmGate.model .empty
        (QubitLayout.canonical (ControlledFrame.encoding width).width).toQuantum =>
      unitaryOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
        ctx.quantumLayout sameWires (bankCore within (match role with
          | .normal => normalCoreAt width body
          | .reuse => (ControlledResidentReuse.layout width).place (normalCoreAt width body)))
    (placed original).matrix environment =
      (placed unload).matrix environment * (placed output).matrix environment *
        (placed core).matrix environment * (placed length).matrix environment *
        (placed folded).matrix environment * (placed main).matrix environment := by
  have transported := congrArg (physicalOperator role within sameWires) factorization
  simp only [physicalOperator_mul] at transported
  dsimp only
  simpa only [physical_matrix] using transported

private lemma source_physical_matrix {w width : Nat} {ctx : RuntimeCtx .quantum}
    (role : FoldPlacement.Role) (within : width ≤ w + 1)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (gates : List (GateSpec (SharedEEA.encoding width)))
    (environment : OracleModel.empty.Interpretation) :
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (sourceRoleWord role within gates)).matrix environment =
      (unitaryOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
        ctx.quantumLayout sameWires (bankCore within (match role with
          | .normal => normalCoreAt width (ControlledSourceWord.program width gates)
          | .reuse => (ControlledResidentReuse.layout width).place
              (normalCoreAt width (ControlledSourceWord.program width gates))))).matrix
                environment := by
  cases role <;>
    simp only [sourceRoleWord, StoredWordInput.nativeAt, unitaryOfEqualWires_matrix,
      normal_bankWord_matrix, reuse_bankWord_matrix]

private lemma core_physical_matrix {w width : Nat} {ctx : RuntimeCtx .quantum}
    (role : FoldPlacement.Role) (within : width ≤ w + 1)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (supported : 2 ≤ width) (enough : 2 ≤ width.size)
    (environment : OracleModel.empty.Interpretation) :
    coreOperator role within sameWires false environment =
      (unitaryOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
        ctx.quantumLayout sameWires (bankCore within (match role with
          | .normal => normalCoreAt width (pairedCore width enough)
          | .reuse => (ControlledResidentReuse.layout width).place
              (normalCoreAt width (pairedCore width enough))))).matrix environment := by
  cases role <;>
    simp only [coreOperator, Bool.false_eq_true, ↓reduceIte, normalBody, reuseBody,
      dite_eq_left supported, normalCore, reuseCore]

/-- The actual pure backward core is the full forward core's adjoint on the same bank. -/
lemma whole_core_backward_matrix {w width : Nat} {ctx : RuntimeCtx .quantum}
    (role : FoldPlacement.Role) (within : width ≤ w + 1)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires) (environment : OracleModel.empty.Interpretation) :
    coreOperator role within sameWires true environment =
      star (coreOperator role within sameWires false environment) := by
  simp only [coreOperator, Bool.false_eq_true, ↓reduceIte, unitaryOfEqualWires_matrix]
  rw [UnitaryCircuit.dagger_matrix,
    Subsingleton.elim ((AlgorithmGate.oracleFreeAdjoints .empty).interpretation environment)
      environment]
  exact UnitaryOperator.unitaryOperator_reindex_star _ _

variable {w : Nat} {ctx : RuntimeCtx .quantum}
  (role : FoldPlacement.Role) (modulus : Nat) (nontrivial : 1 < modulus)
  (within : modulus.size ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (environment : OracleModel.empty.Interpretation)

private lemma selected_fold_word :
    FoldPlacement.word role within (FoldProgram.sourceGates modulus) =
      sourceRoleWord role within (FoldProgram.gates modulus) := by
  cases role <;> rfl

private lemma selected_output_word :
    OutputCode.word role within (OutputCorrection.sourceGates modulus) =
      sourceRoleWord role within (OutputCorrection.gates modulus) := by
  cases role <;> rfl

/-- The complete original program has the same six ordered physical factors in either role. -/
lemma whole_original_program_factors :
    let original := match role with
      | .normal => ControlledResidentNormal.program modulus nontrivial
      | .reuse => ControlledResidentReuse.forward modulus nontrivial
    let native := fun gates : List (GateSpec (RuntimeBank.prefixEncoding w)) =>
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires gates).matrix environment
    (unitaryOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
        ctx.quantumLayout sameWires (bankCore within original)).matrix environment =
      native (sourceRoleWord role within (OutputPortProgram.gates modulus)) *
        native (OutputCode.word role within (OutputCorrection.sourceGates modulus)) *
        coreOperator role within sameWires false environment *
        native (sourceRoleWord role within (InitialLengthWrite.gates modulus.size)) *
        native (FoldPlacement.word role within (FoldProgram.sourceGates modulus)) *
        native (sourceRoleWord role within (Work1Constant.gates modulus.size
          (BitVec.equivFin (InitialPortProgram.mask modulus)))) := by
  have supported : 2 ≤ modulus.size := Nat.lt_size.mpr nontrivial
  have enough := PredicateLayout.modulus_length_width modulus nontrivial
  have folded := selected_fold_word role modulus within
  have corrected := selected_output_word role modulus within
  have actual := physical_six_factors (w := w) (width := modulus.size) (ctx := ctx)
    role within sameWires (ControlledParallel.program modulus nontrivial)
    (ControlledInitialization.loadProgram modulus)
    (ControlledSourceWord.program modulus.size (FoldProgram.gates modulus))
    (ControlledSourceWord.program modulus.size (InitialLengthWrite.gates modulus.size))
    (pairedCore modulus.size enough)
    (ControlledSourceWord.program modulus.size (OutputCorrection.gates modulus))
    (ControlledCompletion.unloadProgram modulus) environment
    (controlled_original_factors modulus nontrivial environment)
  have mainMatrix := source_physical_matrix (w := w) (ctx := ctx) role within sameWires
    (Work1Constant.gates modulus.size (BitVec.equivFin (InitialPortProgram.mask modulus)))
    environment
  have foldPhysical := source_physical_matrix (w := w) (ctx := ctx) role within sameWires
    (FoldProgram.gates modulus) environment
  have foldMatrix := (native_word_matrix_congr sameWires environment folded).trans foldPhysical
  have lengthMatrix := source_physical_matrix (w := w) (ctx := ctx) role within sameWires
    (InitialLengthWrite.gates modulus.size) environment
  have coreMatrix := core_physical_matrix (w := w) (ctx := ctx) role within sameWires
    supported enough environment
  have outputPhysical := source_physical_matrix (w := w) (ctx := ctx) role within sameWires
    (OutputCorrection.gates modulus) environment
  have outputMatrix :=
    (native_word_matrix_congr sameWires environment corrected).trans outputPhysical
  have unloadMatrix := source_physical_matrix (w := w) (ctx := ctx) role within sameWires
    (OutputPortProgram.gates modulus) environment
  have first := matrix_product_congr unloadMatrix outputMatrix
  have withCore := matrix_product_congr first coreMatrix
  have withLength := matrix_product_congr withCore lengthMatrix
  have withFold := matrix_product_congr withLength foldMatrix
  have product := matrix_product_congr withFold mainMatrix
  exact actual.trans product.symm

/-- Fresh reversal uses the six original factors' adjoints in the exact reverse order. -/
lemma whole_original_program_adjoint_factors :
    let original := match role with
      | .normal => ControlledResidentNormal.program modulus nontrivial
      | .reuse => ControlledResidentReuse.forward modulus nontrivial
    let native := fun gates : List (GateSpec (RuntimeBank.prefixEncoding w)) =>
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires gates).matrix environment
    star ((unitaryOfEqualWires
        (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
        ctx.quantumLayout sameWires (bankCore within original)).matrix environment) =
      star (native (sourceRoleWord role within (Work1Constant.gates modulus.size
        (BitVec.equivFin (InitialPortProgram.mask modulus))))) *
        star (native (FoldPlacement.word role within (FoldProgram.sourceGates modulus))) *
        star (native (sourceRoleWord role within (InitialLengthWrite.gates modulus.size))) *
        coreOperator role within sameWires true environment *
        star (native (OutputCode.word role within (OutputCorrection.sourceGates modulus))) *
        star (native (sourceRoleWord role within (OutputPortProgram.gates modulus))) := by
  have forward := whole_original_program_factors (w := w) (ctx := ctx)
    role modulus nontrivial within sameWires environment
  simpa only [star_mul, mul_assoc, whole_core_backward_matrix] using congrArg star forward

end

end Inversion.Runtime.Whole

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
