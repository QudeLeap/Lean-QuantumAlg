/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.JointCells
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Program
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Readout.Terminal
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Member.Parent
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.BankReset

/-!
# One actual runtime member with its original paid terminal packing

The caller's stored generator, target and modulus are the inputs of the
real two-stream member. The actual paid adapter writes the original
terminal encoding in an existing caller cell. Retry uses the same bank
and its original parallel reset before the paid modulus-dependent loader.
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial

noncomputable section

open Execution Execution.Instrument
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured.Runtime

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

private abbrev Bank := context caller noQuantum m ell width

variable (generator target : CInputRef caller (.unsignedWord width))
  (modulus : CInputRef caller (.unsignedWord (width + 1)))
  (result : CWriteRef caller (.bits (resultBits m ell)))

/-- The original result destination keeps its physical storage identity below the bank. -/
def destination : CWriteRef (Bank caller noQuantum m ell width) (.bits (resultBits m ell)) :=
  (parentTransport caller noQuantum m ell width).liftWrite result

/-- The real paid packing instruction on the original retained chronological cells. -/
def pack : Circuit model (Bank caller noQuantum m ell width) (Bank caller noQuantum m ell width) :=
  Packing.code caller noQuantum m ell width (destination caller noQuantum m ell width result)

/-- One already-seeded member uses its runtime operands and materializes its terminal. -/
def sampled : Circuit model (Bank caller noQuantum m ell width)
    (Bank caller noQuantum m ell width) :=
  (Member.program caller noQuantum m ell width generator target modulus).seq
    (pack caller noQuantum m ell width result)

/-- Allocating and seeding the real bank is followed by the runtime member itself. -/
def prepared : Circuit model caller (Bank caller noQuantum m ell width) :=
  (Preparation.runtimePrepare caller noQuantum m ell width modulus).seq
    (Member.program caller noQuantum m ell width generator target modulus)

/-- A standalone trial pays for its seed, both streams and original terminal packing. -/
def program : Circuit model caller (Bank caller noQuantum m ell width) :=
  (prepared caller noQuantum m ell width generator target modulus).seq
    (pack caller noQuantum m ell width result)

/-- Retry resets the entire existing bank and reloads from the same actual modulus read. -/
def restart : Circuit model (Bank caller noQuantum m ell width)
    (Bank caller noQuantum m ell width) :=
  (BankReset.code caller noQuantum m ell width).seq
    (Preparation.seedProgram width (context_wires caller noQuantum m ell width)
      (Stream.input caller noQuantum m ell width modulus))

/-- A chronological retry member writes its terminal before resetting the same bank. -/
def round : Circuit model (Bank caller noQuantum m ell width) (Bank caller noQuantum m ell width) :=
  (sampled caller noQuantum m ell width generator target modulus result).seq
    (restart caller noQuantum m ell width modulus)

/-- The standalone trial exposes its actual packed destination and all live storage. -/
def run : AlgorithmRun model caller (Bank caller noQuantum m ell width)
    (.bits (resultBits m ell)) :=
  ⟨program caller noQuantum m ell width generator target modulus result,
    Output.all _ (.read (.storage (destination caller noQuantum m ell width result).toCStorageRef))⟩

private def packActual (environment : model.Environment) :
    RecordedInstrument (pack caller noQuantum m ell width result) Unit environment :=
  Prepared.classicalActual _ environment
    (fun before =>
      let next := BitWord.instructionStep (execution := model) (Packing.operation caller
        noQuantum m ell width (destination caller noQuantum m ell width result)) before.1
      ((next.1, before.2), next.2))
    (fun reference _ _ state => Packing.measuredPacking_execute caller noQuantum m ell width
      (destination caller noQuantum m ell width result) (Reference := reference) state)

/-- The packed member's actual finite outcome retains the real member and native pack path. -/
def sampledActual (environment : model.Environment) :
    RecordedInstrument.Packed
      (sampled caller noQuantum m ell width generator target modulus result) environment :=
  let member := Member.actual caller noQuantum m ell width generator target modulus environment
  letI : Fintype member.1 := member.2.1
  (member.2.2.seq (packActual caller noQuantum m ell width result environment)).pack

/-- The actual packing operator is the identity on the whole bank. -/
lemma sampled_actual_operator (environment : model.Environment) :
    let member := Member.actual caller noQuantum m ell width generator target modulus environment
    let chosen := sampledActual caller noQuantum m ell width generator target modulus
      result environment
    letI : Fintype member.1 := member.2.1
    letI : Fintype chosen.1 := chosen.2.1
    ∀ before (outcome : member.1),
      chosen.2.2.operator before ((outcome, ()) : chosen.1) =
        member.2.2.operator before outcome := by
  intros
  exact one_mul _

section Terminal

variable (generator' target' : CInputRef caller (.unsignedWord (width + 1)))
  (modulus' : CInputRef caller (.unsignedWord (width + 2)))

/-- The paid native pack writes exactly the original complete terminal in the caller Store. -/
lemma sampled_actual_parent_store (environment : model.Environment) :
    let member := Member.actual caller noQuantum m ell (width + 1) generator' target' modulus'
      environment
    let chosen := sampledActual caller noQuantum m ell (width + 1) generator' target' modulus'
      result environment
    letI : Fintype member.1 := member.2.1
    letI : Fintype chosen.1 := chosen.2.1
    ∀ before (outcome : member.1),
      parentStore caller noQuantum m ell (width + 1)
          (chosen.2.2.record before ((outcome, ()) : chosen.1)).1.1 =
        (parentStore caller noQuantum m ell (width + 1) before.1).write result
          (.bits (measuredMemberTerminalEquiv m ell (width + 1)
            (jointTags caller noQuantum m ell (width + 1) generator' target' modulus'
              environment outcome))) := by
  dsimp only
  intro before outcome
  let member := Member.actual caller noQuantum m ell (width + 1) generator' target' modulus'
    environment
  let : Fintype member.1 := member.2.1
  let observed := (member.2.2.record before outcome).1.1
  let tags := jointTags caller noQuantum m ell (width + 1) generator' target' modulus'
    environment outcome
  let operation := Packing.operation caller noQuantum m ell (width + 1)
    (destination caller noQuantum m ell (width + 1) result)
  change parentStore caller noQuantum m ell (width + 1) (observed.applyOp operation) =
    (parentStore caller noQuantum m ell (width + 1) before.1).write result
      (.bits (measuredMemberTerminalEquiv m ell (width + 1) tags))
  refine (Packing.measuredPacking_parentStore caller noQuantum m ell (width + 1)
    result observed).trans ?_
  have returned : observed = memberReadoutStore caller noQuantum m ell (width + 1) before.1
      tags := actual_result_store caller noQuantum m ell width generator' target' modulus'
        environment before outcome
  rw [returned, memberReadoutStore_parentStore, memberReadoutStore_resultRead,
    measuredPackedReadout_terminal caller noQuantum m ell (width + 1) before.1 tags]
  rfl

/-- The real lifted output cell returns the terminal of that same measured outcome. -/
lemma sampled_actual_terminal (environment : model.Environment) :
    let member := Member.actual caller noQuantum m ell (width + 1) generator' target' modulus'
      environment
    let chosen := sampledActual caller noQuantum m ell (width + 1) generator' target' modulus'
      result environment
    letI : Fintype member.1 := member.2.1
    letI : Fintype chosen.1 := chosen.2.1
    ∀ before (outcome : member.1),
      (chosen.2.2.record before ((outcome, ()) : chosen.1)).1.1.read
          (.storage (destination caller noQuantum m ell (width + 1) result).toCStorageRef) =
        .bits (measuredMemberTerminalEquiv m ell (width + 1)
          (jointTags caller noQuantum m ell (width + 1) generator' target' modulus'
            environment outcome)) := by
  dsimp only
  intro before outcome
  have parent := congrArg (fun store : Store caller => store.read (.storage result.toCStorageRef))
    (sampled_actual_parent_store caller noQuantum m ell width result generator' target'
      modulus' environment before outcome)
  rw [measuredParentStore_read, Store.read_write_same] at parent
  exact parent

end Terminal

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial
