/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Seed.Native
import all QuantumAlg.Components.Encoded.BitGates.WirePlacement.Subsystem.Product

/-! # The original intrinsic seed through the actual carrier and complete Window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed

noncomputable section

open EncodedBit MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentReuse.WidthPlacement ControlledResidentWidthPlacement

/-- The original seed retains its exact full matrix under the actual resident-width placement. -/
lemma carrier_seed_matrix {small capacity : Nat} (within : small ≤ capacity)
    (positive : 0 < small.size) (capacityPositive : 0 < capacity.size) (tail : BitVec 3)
    (environment : OracleModel.empty.Interpretation) :
    (ControlledResidentWidthPlacement.place within
      (ControlledResidentSeed.program small positive tail)).matrix environment =
      Gate.maskedProduct (QubitLayout.canonical (Frame.encoding capacity).width).toQuantum
        .empty Gate.XOp (fun index => ((pointTarget capacity capacityPositive).bit index).wire)
        (fun _ => rfl) (fun index => (ResidentSeed.constant tail).val.testBit index.val)
        environment := by
  have actual := WireSubsystem.program_maskedProduct (subsystem within)
    (encoding_total small) (encoding_total capacity) .empty Gate.XOp
    (fun index => ((pointTarget small positive).bit index).wire)
    (fun index => (ResidentSeed.constant tail).val.testBit index.val)
    (ControlledResidentSeed.program small positive tail) environment
    (original_seed_matrix small positive tail environment)
  refine actual.trans ?_
  apply Gate.maskedProduct_congr
  intro index
  exact congrArg (fun bit : EncodedBit (Frame.encoding capacity) => bit.wire)
    (carrier_pointTarget within positive capacityPositive index)

/-- The retained address and extra-selector suffix contribute their full identity operator. -/
lemma window_seed_matrix {small capacity : Nat} (within : small ≤ capacity)
    (positive : 0 < small.size) (capacityPositive : 0 < capacity.size) (tail : BitVec 3)
    (environment : OracleModel.empty.Interpretation) :
    (Window.suffixProgram capacity (ControlledResidentWidthPlacement.place within
      (ControlledResidentSeed.program small positive tail))).matrix environment =
      Gate.maskedProduct (QubitLayout.canonical (Window.encoding capacity).width).toQuantum
        .empty Gate.XOp (fun index => ((windowTarget capacity capacityPositive).bit index).wire)
        (fun _ => rfl) (fun index => (ResidentSeed.constant tail).val.testBit index.val)
        environment := by
  change (UnitaryCircuit.binaryPrefixEmbedding (Frame.encoding capacity).width
    (15 + Window.extraWidth capacity)).liftOperator
      ((ControlledResidentWidthPlacement.place within
        (ControlledResidentSeed.program small positive tail)).matrix environment) = _
  have same := congrArg
    (fun operator =>
      (UnitaryCircuit.binaryPrefixEmbedding (Frame.encoding capacity).width
        (15 + Window.extraWidth capacity)).liftOperator operator)
    (carrier_seed_matrix within positive capacityPositive tail environment)
  refine same.trans ?_
  exact Gate.maskedProduct_embedding
    (UnitaryCircuit.binaryPrefixEmbedding (Frame.encoding capacity).width
      (15 + Window.extraWidth capacity)) .empty Gate.XOp
    (fun index => ((pointTarget capacity capacityPositive).bit index).wire)
    (fun _ => rfl) (fun index => (ResidentSeed.constant tail).val.testBit index.val)
    environment

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed
