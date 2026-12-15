/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Row.Program
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit.Events
import all QuantumAlg.Components.GateModel.Algorithm.Resources.Events

/-! # Independent native event envelopes for runtime unlookup -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeUnlookup

noncomputable section

/-- Complete independent allowance for one original high-address traversal. -/
def halfEnvelope (services : ClassicalOracleModel) (resultWidth lowWidth highRemaining : Nat) :
    ResourcePool (.quantum AlgorithmGate.model .empty BitWord.model services) :=
  (2 ^ highRemaining - 1) • SelectorFrame.hybridForkEnvelope .empty BitWord.model services +
    2 ^ highRemaining • RuntimeRow.rowEnvelope services resultWidth (2 ^ lowWidth)

/-- The original pair of high halves includes both real top-bit flips. -/
def phaseEnvelope (services : ClassicalOracleModel) (resultWidth lowWidth highRemaining : Nat) :
    ResourcePool (.quantum AlgorithmGate.model .empty BitWord.model services) :=
  ResourcePool.singleton
    (model := .quantum AlgorithmGate.model .empty BitWord.model services) (.gate .singleQubit) +
    (halfEnvelope services resultWidth lowWidth highRemaining +
      (ResourcePool.singleton
    (model := .quantum AlgorithmGate.model .empty BitWord.model services) (.gate .singleQubit) +
        halfEnvelope services resultWidth lowWidth highRemaining))

/-- Independent complete allowance for native unary preparation and its inverse. -/
def unaryEnvelope (services : ClassicalOracleModel) (width : Nat) :
    ResourcePool (.quantum AlgorithmGate.model .empty BitWord.model services) :=
  AlgorithmGate.gateEnvelope BitWord.model services 1 (2 ^ width - 1) (2 ^ width - 1)

/-- Original unary preparation, paid feedback and true unary inverse. -/
def restorationEnvelope (services : ClassicalOracleModel)
    (resultWidth lowWidth highRemaining : Nat) :
    ResourcePool (.quantum AlgorithmGate.model .empty BitWord.model services) :=
  unaryEnvelope services lowWidth +
    (phaseEnvelope services resultWidth lowWidth highRemaining + unaryEnvelope services lowWidth)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeUnlookup
