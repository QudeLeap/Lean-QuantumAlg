/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Recycling.ClassicalFrame.Layout
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Frame
import all QuantumAlg.Components.Classical.FirstAccepted.Circuit
import all QuantumAlg.Components.Classical.FirstAccepted.Direct.Optional.Allocation
import all QuantumAlg.Components.GateModel.Algorithm

/-!
# The physical measured RSA frame and its native first-success selection

The original parent cells keep their identity under the measured bank.
Selection runs the fixed paid fold over those same chronological factors.
-/

namespace QuantumAlg.Factoring.RSA.Measured.Program

noncomputable section

variable [configuration : Configuration]

open Execution ClassicalRoutines EkeraHastadStyle.Canonical ShortDLP.CompiledMAU.Recycling.Measured

local instance {A : Type} : DecidableEq A := Classical.decEq A

private abbrev MeasuredRSAModel : ExecutionModel :=
  .quantum AlgorithmGate.model .empty BitWord.model

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

/-- The parent allocates its sole quantum bank over this complete classical frame. -/
def readyContext (count : Nat) : RuntimeCtx .quantum :=
  ShortDLP.CompiledMAU.Recycling.Measured.context (Recycling.ClassicalFrame.context base N count)
    (Recycling.ClassicalFrame.frameNoQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)

/-- Original parent cells retain their exact physical identity under the measured frame. -/
def bankWrite (count : Nat) {shape : CShape}
    (ref : CWriteRef (Recycling.ClassicalFrame.context base N count) shape) :
    CWriteRef (readyContext base noQuantum N count) shape :=
  (ShortDLP.CompiledMAU.Recycling.Measured.parentTransport
    (Recycling.ClassicalFrame.context base N count)
    (Recycling.ClassicalFrame.frameNoQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)).liftWrite ref

/-- The entire original classical batch frame is retained below the measured arithmetic bank. -/
def parentStoreAt (count : Nat) (stored : Store (readyContext base noQuantum N count)) :
    Store (Recycling.ClassicalFrame.context base N count) :=
  parentStore (Recycling.ClassicalFrame.context base N count)
    (Recycling.ClassicalFrame.frameNoQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) stored

/-- Real optional selection reads every chronological factor and writes the final output. -/
def select (count : Nat) :
    Circuit MeasuredRSAModel (readyContext base noQuantum N count)
      (readyContext base noQuantum N count) :=
  FirstAccepted.Direct.Optional.Allocation.into (model := MeasuredRSAModel)
    (fun batch => FirstAccepted.cellRead (bankWrite base noQuantum N count
      (Recycling.ClassicalFrame.factorRef base N count batch)))
    (bankWrite base noQuantum N count (Recycling.ClassicalFrame.selectedRef base N count))

end

end QuantumAlg.Factoring.RSA.Measured.Program
