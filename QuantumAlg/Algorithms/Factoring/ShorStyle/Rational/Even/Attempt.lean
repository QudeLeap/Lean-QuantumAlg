/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint

/-! # The rational run's paid stored-parity dispatch and verified even attempt -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution ClassicalRoutines ClassicalWorkspace

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}

private def evenRecoveryBody (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (parameter : CInputRef ctx (ParameterShape width)) (phase : CInputRef ctx (.bits (2 * width)))
    (output : CWriteRef ctx (.option (.unsignedWord width)))
    {inner : RuntimeCtx .quantum} (cells : Cells inner (CapacityRound.fields width))
    (_ : cells.Distinct) (transport : Transport ctx inner)
    (_ : cells.TransportSeparated transport) : Circuit (CapacityQuery.model width) inner inner :=
  let localRefs := CapacityRound.refs cells transport modulus parameter phase output
  .seq (CapacityRecovery.clear localRefs.zero)
    (.seq (ConstantWord.circuit localRefs.one 1) (CapacityRecovery.even localRefs))

private def evenRecover (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (parameter : CInputRef ctx (ParameterShape width)) (phase : CInputRef ctx (.bits (2 * width)))
    (output : CWriteRef ctx (.option (.unsignedWord width))) :
    Circuit (CapacityQuery.model width) ctx ctx :=
  withCells (model := CapacityQuery.model width) ctx (CapacityRound.fields width)
    (evenRecoveryBody modulus parameter phase output)

private def paidEven (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width) :
    Circuit (CapacityQuery.model width) (CapacityLoop.parameterized ctx width)
      (CapacityLoop.next ctx width) :=
  let sampled := CapacityLoop.parameterized ctx width
  let input := CapacityLoop.liftSampleRead modulus width
  let feedback := CapacityLoop.feedbackAtSample refs
  let parameter := CapacityLoop.parameterCell ctx width
  .seq (CapacityObservation.allocate sampled width)
    (.seq (evenRecover (CapacityObservation.liftInput sampled width input)
        (CapacityObservation.liftInput sampled width (.storage parameter.toCStorageRef))
        (.storage (CapacityObservation.phaseRef sampled width).toCStorageRef)
        (CapacityObservation.liftWrite sampled width feedback.result))
      (CapacityRound.feedback feedback))

/-- Even attempts keep the original retained frame and pay the checked factor write and feedback. -/
def evenAttempt (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width) :
    Circuit (CapacityQuery.model width) ctx (CapacityLoop.next ctx width) :=
  .seq (CapacityLoop.sampleAllocation ctx width)
    (.seq (CapacityLoop.parameterAllocation ctx width) (paidEven modulus refs))

/-- The actual low bit selects the original sampled round or the paid factor-two check. -/
def parityAttempt (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) :
    Circuit (CapacityQuery.model width) ctx (CapacityLoop.next ctx width) :=
  .ifBit (.wordBitGet modulus (Fin.last width))
    (CapacityLoop.attempt modulus refs wires) (evenAttempt modulus refs)

/-- Both paid alternatives retain precisely the original chronological storage layout. -/
def parityBody (count : Nat) : ∀ {caller : RuntimeCtx .quantum},
    CInputRef caller (.unsignedWord (width + 1)) → CapacityRound.FeedbackRefs caller width →
    (CapacityQuery.layout width).wires = caller.quantumLayout.wires →
    Circuit (CapacityQuery.model width) caller (CapacityLoop.context caller width count) :=
  match count with
  | 0 => fun _ _ _ => .id _
  | count + 1 => fun modulus refs wires =>
      .seq (parityAttempt modulus refs wires)
        (parityBody count (CapacityLoop.nextInput modulus width) (CapacityLoop.nextFeedback refs)
          (CapacityLoop.nextWires wires))

/-- One actual selector and one paid verification or sampled attempt for each requested slot. -/
def parityCode (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) (count : Nat) :
    Circuit (CapacityQuery.model width) ctx (CapacityLoop.context ctx width count) :=
  .seq (parityBody count modulus refs wires) (CapacityLoop.pack count refs)

/-- The original initialization and exact result observation accompany the stored parity loop. -/
def runAtCount (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    (width : Nat) (positive : 0 < width) (modulus : CInputRef base (.unsignedWord (width + 1))) :
    (count : Nat) → AlgorithmRun (CapacityQuery.model width) base
      (CapacityMachine.post base noQuantum width count) (.option (.unsignedWord width))
  | 0 => CapacityMachine.runAtCount base noQuantum width positive modulus 0
  | count + 1 =>
      { code := .seq (CapacityMachine.ready base noQuantum width)
          (parityCode (CapacityMachine.liftInput base noQuantum width modulus)
            (CapacityMachine.refs base noQuantum width) (CapacityMachine.bankWires base noQuantum
              width) (count + 1))
        output := (CapacityMachine.runAtCount base noQuantum width positive modulus
          (count + 1)).output }

end

end QuantumAlg.Factoring.ShorStyle.Rational
