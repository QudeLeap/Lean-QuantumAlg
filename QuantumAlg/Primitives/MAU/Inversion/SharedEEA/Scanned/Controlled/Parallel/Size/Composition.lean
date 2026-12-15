/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Components.Encoded.BitGates.Parallel.Size
import all QuantumAlg.Components.Encoded.BitGates.Predicate.Compute
import all QuantumAlg.Components.Encoded.BitGates.WirePlacement.Subsystem.Size
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Resources.Empty
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-! # Bound native syntax from a proved constructor shape and its charged gate word -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel

noncomputable section

open EncodedBit GateSpec UnitaryCircuit

/-- A certificate for the concrete stored syntax, with every listed overhead node counted. -/
def SizeBound {count : Nat} {layout : QuantumLayout count}
    (program : UnitaryCircuit AlgorithmGate.model .empty layout) (factor overhead : Nat) : Prop :=
  program.size ≤ factor * program.eventCost.card + overhead

namespace SizeBound

variable {count : Nat} {layout : QuantumLayout count}
  {program left right : UnitaryCircuit AlgorithmGate.model .empty layout}
  {factor before after overhead first second : Nat}

lemma enlarge_factor (bounded : SizeBound program before overhead) (grows : before ≤ after) :
    SizeBound program after overhead :=
  bounded.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ grows) _)

lemma enlarge_overhead {small large : Nat} (bounded : SizeBound program factor small)
    (grows : small ≤ large) : SizeBound program factor large :=
  bounded.trans (Nat.add_le_add_left grows _)

lemma native_gate {Data : Type} {encoding : BinaryLabelEncoding Data}
    (physical : QubitLayout encoding.width) (gate : GateSpec encoding) :
    SizeBound (gate.program physical .empty) 2 0 := by
  change 1 ≤ 2
  decide

lemma native_list {Data : Type} {encoding : BinaryLabelEncoding Data}
    (physical : QubitLayout encoding.width) (gates : List (GateSpec encoding)) :
    SizeBound (programList physical .empty gates) 2 1 :=
  (gateSpec_programList_size_eventCard physical .empty gates).le

lemma seq (firstBound : SizeBound left factor first) (secondBound : SizeBound right factor second) :
    SizeBound (left.seq right) factor (1 + first + second) := by
  unfold SizeBound at *
  rw [unitaryCircuit_seq_size, seq_eventCost, Multiset.card_add, Nat.mul_add]
  omega

lemma at_prefix {width : Nat} (suffix : Nat)
    {inner : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical width).toQuantum} (bound : SizeBound inner factor overhead) :
    SizeBound (onBinaryPrefix suffix inner) factor (1 + overhead) := by
  unfold SizeBound at *
  have events : (onBinaryPrefix suffix inner).eventCost = inner.eventCost :=
    unitaryCircuit_onBinaryPrefix_eventCost suffix inner
  calc
    _ = 1 + inner.size := unitaryCircuit_onBinaryPrefix_size suffix inner
    _ ≤ factor * inner.eventCost.card + (1 + overhead) := by omega
    _ = _ := congrArg (fun pool => factor * pool.card + (1 + overhead)) events.symm

lemma subsystem {Source Target : Type} {source : BinaryLabelEncoding Source}
    {target : BinaryLabelEncoding Target} (placement : WireSubsystem source target)
    (sourceOnto : Function.Surjective source.encode)
    (targetOnto : Function.Surjective target.encode)
    {inner : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical source.width).toQuantum} (bound : SizeBound inner factor overhead) :
    SizeBound (placement.program sourceOnto targetOnto inner) factor (2 + overhead) := by
  unfold SizeBound at *
  have shape := WireSubsystem.program_size placement sourceOnto targetOnto inner
  have events : (placement.program sourceOnto targetOnto inner).eventCost = inner.eventCost := by
    rw [← ofList_eventTrace_eq_eventCost, WireSubsystem.program_eventTrace,
      ofList_eventTrace_eq_eventCost]
  rw [shape, events]
  omega

lemma place {Source Target : Type} {source : BinaryLabelEncoding Source}
    {target : BinaryLabelEncoding Target} (placement : FullPlacement source target)
    {inner : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical source.width).toQuantum} (bound : SizeBound inner factor overhead) :
    SizeBound (placement.place inner) factor (1 + overhead) := by
  unfold SizeBound at *
  have shape := FullPlacement.place_size placement inner
  have events : (placement.place inner).eventCost = inner.eventCost := by
    rw [← ofList_eventTrace_eq_eventCost, FullPlacement.place_eventTrace,
      ofList_eventTrace_eq_eventCost]
  rw [shape, events]
  omega

/-- The actual generated cleanup may expand an indexed construction into sequence nodes. -/
lemma dagger (bound : SizeBound program factor overhead) :
    SizeBound (program.dagger (AlgorithmGate.oracleFreeAdjoints .empty))
      (2 * factor) (2 * overhead - 1) := by
  unfold SizeBound at *
  rw [AlgorithmGate.algorithmGate_emptyAdjoints_eventCost, Nat.mul_assoc]
  have inverse := AlgorithmGate.oracleFreeAdjoints_size_le .empty program
  omega

/-- Both stored executions of the preparation and the actual selected word are counted. -/
lemma predicate {Data : Type} {encoding : BinaryLabelEncoding Data}
    {prepare select : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical encoding.width).toQuantum}
    (prep : SizeBound prepare 4 first) (selected : SizeBound select factor second)
    (enough : 6 ≤ factor) :
    SizeBound (PredicateCompute.program prepare select) factor (1 + 3 * first + second) := by
  unfold SizeBound at *
  simp only [PredicateCompute.program, unitaryCircuit_seq_size, seq_eventCost,
    AlgorithmGate.algorithmGate_emptyAdjoints_eventCost, Multiset.card_add, Nat.mul_add]
  have inverse := AlgorithmGate.oracleFreeAdjoints_size_le .empty prepare
  have rate := Nat.mul_le_mul_right prepare.eventCost.card enough
  omega

end SizeBound

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel
