/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery
import all QuantumAlg.Components.Classical.ConstantWord.Circuit
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.Trivial.Native

/-! # Paid count, actual Fourier sampling, and original checked recovery share one live scope -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution OrderPreparation.Runtime ClassicalRoutines

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry}
    {left right caller : RuntimeCtx .quantum}
    {separate : RuntimeCtx.StorageDisjoint left right}
    {first : Bank left geometry.orderWidth} {second : Bank right geometry.orderWidth}
    {countWidth : Nat}

/-- Nontrivial instances sample and recover exactly one selected prefix of the same retained
batch. The paid controller writes the count consumed in both loops. -/
def roundsWithPreparation (preparation : Circuit (geometry.model G) caller caller)
    (inputs : Inputs geometry G caller)
    (sameWires : geometry.layout.wires = caller.quantumLayout.wires)
    (qubits : ∀ wire : Fin caller.systemCount, (caller.quantumLayout.wire wire).dimension = 2)
    (resetScratch : CWriteRef caller (.finite 2))
    (calibrate : Circuit (geometry.model G) caller caller)
    (reads : RetryReads caller countWidth) (capacity : Nat)
    (readouts : Fin capacity → Fin (geometry.phaseWidth + geometry.phaseWidth) → ZReadout caller)
    (samples : Fin capacity → CInputRef caller (sampleShape geometry))
    (output : CWriteRef caller (.option (.unsignedWord geometry.phaseWidth))) :
    Circuit (geometry.model G) caller caller :=
  let round := fun slot : Fin capacity =>
    roundWithPreparation preparation sameWires qubits (List.ofFn (readouts slot)) resetScratch
  calibrate.seq ((selectedSampling reads capacity Fin.val round).seq
    (recover inputs reads capacity samples output))

/-- Nontrivial instances sample and recover exactly one selected prefix of the same retained
batch. The paid controller writes the count consumed in both loops. -/
def roundsInto (placement : BankPlacement separate first second caller)
    (inputs : Inputs geometry G caller)
    (sameWires : geometry.layout.wires = caller.quantumLayout.wires)
    (qubits : ∀ wire : Fin caller.systemCount, (caller.quantumLayout.wire wire).dimension = 2)
    (resetScratch : CWriteRef caller (.finite 2))
    (calibrate : Circuit (geometry.model G) caller caller)
    (reads : RetryReads caller countWidth) (capacity : Nat)
    (readouts : Fin capacity → Fin (geometry.phaseWidth + geometry.phaseWidth) → ZReadout caller)
    (samples : Fin capacity → CInputRef caller (sampleShape geometry))
    (output : CWriteRef caller (.option (.unsignedWord geometry.phaseWidth))) :
    Circuit (geometry.model G) caller caller :=
  roundsWithPreparation (prepare placement inputs) inputs sameWires qubits resetScratch calibrate
    reads capacity readouts samples output

private def orderComparison (inputs : Inputs geometry G caller)
    (one : CWriteRef caller (.unsignedWord (geometry.orderWidth + 1)))
    (isOne : CWriteRef caller .bit) :
    ClassicalOp (.product (.unsignedWord (geometry.orderWidth + 1))
      (.unsignedWord (geometry.orderWidth + 1))) .bit caller caller :=
  ClassicalOp.wordBinary .equal (geometry.orderWidth + 1) caller
    (.product inputs.order (.storage one.toCStorageRef)) isOne

private def orderGuard (inputs : Inputs geometry G caller)
    (one : CWriteRef caller (.unsignedWord (geometry.orderWidth + 1)))
    (isOne : CWriteRef caller .bit) : Circuit (geometry.model G) caller caller :=
  (ConstantWord.circuit (model := geometry.model G) one 1).seq
    (BitWord.instruction (execution := geometry.model G) (orderComparison inputs one isOne))

/-- The actual order controls the original certain-zero branch with the same stored program. -/
def orderCase (inputs : Inputs geometry G caller)
    (one : CWriteRef caller (.unsignedWord (geometry.orderWidth + 1)))
    (isOne : CWriteRef caller .bit)
    (output : CWriteRef caller (.option (.unsignedWord geometry.phaseWidth)))
    (nontrivial : Circuit (geometry.model G) caller caller) :
    Circuit (geometry.model G) caller caller :=
  (orderGuard inputs one isOne).seq
    (.ifBit (.storage isOne.toCStorageRef) (FiniteCyclicDLP.Trivial.Native.zeroInto output)
      nontrivial)

/-- At the original physical placement, the shared resident bank has exactly 2t+n systems. -/
lemma resident_qubitCount (geometry : Geometry)
    (sameWires : geometry.layout.wires = caller.quantumLayout.wires) :
    caller.systemCount = 2 * geometry.phaseWidth + geometry.orderWidth := by
  have count := congrArg List.length sameWires
  rw [QuantumLayout.wires_length, QuantumLayout.wires_length, Geometry.qubitCount] at count
  omega

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
