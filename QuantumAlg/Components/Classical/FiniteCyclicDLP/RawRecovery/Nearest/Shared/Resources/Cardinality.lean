/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Exposure.Cardinality
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.Shared.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.Shared.Resources.Checked
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.Shared.Resources.Preparation
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Resources
import Lean.Elab.Tactic.Omega

/-! # Classical events for the nearest checker with an order read at runtime -/

namespace QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest.Shared

open Execution RawRecovery.Native

variable (model : ExecutionModel) [BitWord.Selected model] (sourceWidth width : Nat)

/-- Reading the order takes one resize. The two frequency corrections each take seven slots. -/
lemma preparationEnvelope_card_le :
    (preparationEnvelope model sourceWidth width).card ≤ 6 * width + 24 := by
  have finalization := preparationFinalEnvelope_card_le model width
  simp only [preparationEnvelope, Multiset.card_add, measuredDecodeEnvelope,
    TerminalDecode.envelope, TerminalDecode.bitEnvelope, ResourcePool.scale,
    ResourcePool.singleton, Multiset.card_nsmul, Multiset.card_replicate,
    ResourcePool.ofList, Multiset.coe_card, Word.Split.splitTrace, Word.Split.shiftTrace,
    preparationSeedEvents, Word.PowerOfTwo.shiftTrace, Nearest.scaleBodyEvents,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

/-- Include the stored-modulus inverse, the selected recovery and its three result copies. -/
lemma singleExposureEnvelope_card_le :
    (singleExposureEnvelope model sourceWidth width).card ≤ 36 * width + 107 := by
  have preparation := preparationEnvelope_card_le model sourceWidth width
  have checked := NumberTheory.Checked.Native.Shared.checkedInverseEnvelope_card_le model width
  simp only [singleExposureEnvelope, checkedExposureEnvelope, Multiset.card_add,
    ResourcePool.ofList, Multiset.coe_card, selectedExposureEvents_length, ite_true]
  omega

end QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest.Shared
