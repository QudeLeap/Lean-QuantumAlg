/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Size
import all QuantumAlg.Components.GateModel.Algorithm.Resources
import all QuantumAlg.Primitives.MAU.Addition.TTK.Placement.Size
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.SignQuotient
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Size.Composition

/-! # Static syntax of the full original sign and quotient operation -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel

noncomputable section

open EncodedBit NumberTheory.SharedEEA

private lemma address_copy (width : Nat) : SizeBound (AddressCopy.program width) 2 2 :=
  (GateSpec.parallelProgramList_size_eventCard _ _ _ _).le

private lemma address_addition (width : Nat) : SizeBound (AddressAddition.program width) 2 9 :=
  SizeBound.subsystem (AddressAddition.placement width) _ _
    (Addition.TTK.parallelLowRipple_size _).le

private lemma address_phase (width : Nat) : SizeBound (AddressPhase.program width) 2 1 :=
  SizeBound.native_list _ _

private lemma prefix_addition (width : Nat) : SizeBound (PrefixAddition.program width) 2 9 :=
  (Addition.TTK.WordPlacement.program_size (PrefixAddition.placement width)).le

private lemma address_prepare (width : Nat) : SizeBound (AddressPreparation.program width) 2 26 :=
  SizeBound.seq (address_copy width) (SizeBound.seq (address_addition width)
    (SizeBound.seq (address_phase width) (SizeBound.seq (prefix_addition width)
      (address_phase width))))

private lemma scan_callback (width : Nat)
    (label : Fin (2 ^ ScanMetadata.addressWidth width)) :
    SizeBound (SelectionScan.callback width label) 4 1 := by
  unfold SelectionScan.callback
  split
  · unfold SelectionExchange.program fredkinProgram
    exact (SizeBound.native_list _ _).enlarge_factor (by decide)
  · exact Nat.le_refl 1

private lemma selection_scan (width : Nat) : SizeBound (SelectionScan.program width) 4 1 :=
  (SelectionFrame.frame width).program_size_le_of_leaf_bound (QubitLayout.canonical _) .empty
    (SelectionScan.callback width) (SelectionScan.tree width) 1 (by decide) (by decide)
    (scan_callback width)

private lemma selection_body (width : Nat) :
    SizeBound (ControlledSelectionBody.program width) 4 80 :=
  SizeBound.seq ((address_prepare width).enlarge_factor (by decide))
    (SizeBound.seq (selection_scan width) (address_prepare width).dagger)

private lemma selection_enable (width : Nat) :
    SizeBound (ControlledSelectionEnable.program width) 4 1 := by
  unfold ControlledSelectionEnable.program ExternalWord.program
  exact (SizeBound.native_list _ _).enlarge_factor (by decide)

private lemma selection (width : Nat) : SizeBound (ControlledSelection.program width) 4 85 :=
  SizeBound.seq (selection_enable width)
    (SizeBound.seq (SizeBound.at_prefix ExternalWord.flags.width (selection_body width))
      (selection_enable width))

private lemma phase_quotient (width : Nat) :
    SizeBound (ControlledSourceWord.program width (PhaseQuotient.gates width)) 4 1 := by
  unfold ControlledSourceWord.program
  exact (SizeBound.native_list _ _).enlarge_factor (by decide)

private lemma sign_quotient (width : Nat) :
    SizeBound (ControlledSignQuotient.program width) 4 87 :=
  SizeBound.seq (selection width) (phase_quotient width)

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel
