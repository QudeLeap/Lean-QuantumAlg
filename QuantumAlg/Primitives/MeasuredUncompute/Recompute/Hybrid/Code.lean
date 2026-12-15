/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Mask
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord

/-!
# Actual fixed hybrid recomputation and complete stored-mask correction

The supplied forward and reverse are two fixed existing Circuits. They may
contain paid classical reads, clears and stored native choices. This program
does not form an adjoint of a classical history or select syntax from Store.
Both phase schedules read the real full-capacity mask, including high outcomes.
The physical encoding is the complete ambient bank, with its workspace present.
-/

namespace QuantumAlg.MeasuredUncompute.Recompute.Hybrid

noncomputable section

open QuantumAlg Execution EncodedBit

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {allowAllocation : Bool}

/-- An equation for a fixed actual program, with its real overwritten Store and complete paths. -/
def HasRecord (body : Circuit (StoredBits.model services) ctx ctx allowAllocation)
    (record : Store ctx → Store ctx × body.Path)
    (operator : Store ctx → UnitaryOperator ctx.register)
    (environment : (StoredBits.model services).Environment) : Prop :=
  ∀ (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)),
    Circuit.ExecutesStoreUnitaryRecord body record operator environment Reference state

/-- The second actual stage acts on the first stage's real next Store. -/
lemma HasRecord.seq
    (first second : Circuit (StoredBits.model services) ctx ctx allowAllocation)
    (firstRecord : Store ctx → Store ctx × first.Path)
    (secondRecord : Store ctx → Store ctx × second.Path)
    (firstOperator secondOperator : Store ctx → UnitaryOperator ctx.register)
    (environment : (StoredBits.model services).Environment)
    (firstEquation : HasRecord first firstRecord firstOperator environment)
    (secondEquation : HasRecord second secondRecord secondOperator environment) :
    HasRecord (first.seq second)
      (Circuit.sequenceStoreRecord first second firstRecord secondRecord)
      (fun store => secondOperator (firstRecord store).1 * firstOperator store)
      environment := by
  intro Reference History historyFinite state
  exact Circuit.execute_sequenceStoreUnitaryRecord first second firstRecord secondRecord
    firstOperator secondOperator environment firstEquation secondEquation Reference state

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (computed : EncodedBit.Word encoding width) (control : EncodedBit encoding)
  (saved : EncodedBit.Word encoding width)
  (different : ∀ index, control.wire ≠ (saved.bit index).wire)
  (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
  (forward reverse : Circuit (StoredBits.model services) ctx ctx allowAllocation)

/-- The literal fixed compute precedes one real paid full-mask Z schedule. -/
def first : Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  forward.seq (Mask.phaseCode physical sameWires computed mask scratch
    (allowAllocation := allowAllocation))

/-- A new actual reverse program precedes the same stored mask's inactive correction. -/
def last : Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  reverse.seq (Mask.negativeCode physical sameWires control saved different mask scratch
    (allowAllocation := allowAllocation))

/-- One common chronology for native sparse and paid runtime arithmetic implementations. -/
def code : Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  (first physical sameWires computed mask scratch forward).seq
    (last physical sameWires control saved different mask scratch reverse)

variable (forwardRecord : Store ctx → Store ctx × forward.Path)
  (reverseRecord : Store ctx → Store ctx × reverse.Path)

/-- Keep the forward child's full actual path and the real mask-read outputs. -/
def firstRecord : Store ctx → Store ctx ×
    (first physical sameWires computed mask scratch forward).Path :=
  Circuit.sequenceStoreRecord forward
    (Mask.phaseCode physical sameWires computed mask scratch
      (allowAllocation := allowAllocation))
    forwardRecord
    (Mask.phaseRecord physical sameWires computed mask scratch
      (allowAllocation := allowAllocation))

/-- Keep the fresh reverse child's path and both real coherent control flips. -/
def lastRecord : Store ctx → Store ctx ×
    (last physical sameWires control saved different mask scratch reverse).Path :=
  Circuit.sequenceStoreRecord reverse
    (Mask.negativeCode physical sameWires control saved different mask scratch
      (allowAllocation := allowAllocation))
    reverseRecord
    (Mask.negativeRecord physical sameWires control saved different mask scratch
      (allowAllocation := allowAllocation))

/-- Every intermediate actual Store and chronological output is retained. -/
def record : Store ctx → Store ctx ×
    (code physical sameWires computed control saved different mask scratch forward reverse).Path :=
  Circuit.sequenceStoreRecord
    (first physical sameWires computed mask scratch forward)
    (last physical sameWires control saved different mask scratch reverse)
    (firstRecord physical sameWires computed mask scratch forward forwardRecord)
    (lastRecord physical sameWires control saved different mask scratch reverse reverseRecord)

variable (forwardOperator reverseOperator : Store ctx → UnitaryOperator ctx.register)
  (environment : (StoredBits.model services).Environment)

/-- Mathematical effect of the first actual pair, evaluated on the real mask-read Store. -/
def firstOperator (store : Store ctx) : UnitaryOperator ctx.register :=
  Mask.phaseOperator physical sameWires computed mask environment.quantum
    (forwardRecord store).1 * forwardOperator store

/-- Mathematical effect of the second actual pair, with its fresh reverse record. -/
def lastOperator (store : Store ctx) : UnitaryOperator ctx.register :=
  Mask.negativeOperator physical sameWires control saved different mask environment.quantum
    (reverseRecord store).1 * reverseOperator store

/-- Exact complete effect; a Store-indexed proof operator never constructs program syntax. -/
def operator (store : Store ctx) : UnitaryOperator ctx.register :=
  lastOperator physical sameWires control saved different mask reverse reverseRecord
    reverseOperator environment
      (firstRecord physical sameWires computed mask scratch forward forwardRecord store).1 *
    firstOperator physical sameWires computed mask forward forwardRecord
      forwardOperator environment store

/-- The actual forward program and complete-mask feedback compose on every joint CQ block. -/
lemma first_hasRecord (separate : scratch.key ∉ mask.storageKeys)
    (forwardEquation : HasRecord forward forwardRecord forwardOperator environment) :
    HasRecord (first physical sameWires computed mask scratch forward)
      (firstRecord physical sameWires computed mask scratch forward forwardRecord)
      (firstOperator physical sameWires computed mask forward forwardRecord
        forwardOperator environment) environment := by
  apply HasRecord.seq
  · exact forwardEquation
  · intro Reference History historyFinite state
    exact Mask.phaseCode_execute physical sameWires computed mask scratch separate
      environment Reference state (allowAllocation := allowAllocation)

/-- The independently fixed reverse schedule retains its own new classical history. -/
lemma last_hasRecord (separate : scratch.key ∉ mask.storageKeys)
    (reverseEquation : HasRecord reverse reverseRecord reverseOperator environment) :
    HasRecord (last physical sameWires control saved different mask scratch reverse)
      (lastRecord physical sameWires control saved different mask scratch reverse reverseRecord)
      (lastOperator physical sameWires control saved different mask reverse reverseRecord
        reverseOperator environment) environment := by
  apply HasRecord.seq
  · exact reverseEquation
  · intro Reference History historyFinite state
    exact Mask.negativeCode_execute physical sameWires control saved different mask scratch
      separate environment Reference state (allowAllocation := allowAllocation)

/-- Exact original subnormalized CQ execution, with arbitrary Reference and complete histories. -/
lemma code_hasRecord (separate : scratch.key ∉ mask.storageKeys)
    (forwardEquation : HasRecord forward forwardRecord forwardOperator environment)
    (reverseEquation : HasRecord reverse reverseRecord reverseOperator environment) :
    HasRecord (code physical sameWires computed control saved different mask scratch
      forward reverse)
      (record physical sameWires computed control saved different mask scratch
        forward reverse forwardRecord reverseRecord)
      (operator physical sameWires computed control saved different mask scratch
        forward reverse forwardRecord reverseRecord forwardOperator reverseOperator environment)
      environment := by
  exact HasRecord.seq _ _ _ _ _ _ environment
    (first_hasRecord physical sameWires computed mask scratch forward forwardRecord
      forwardOperator environment separate forwardEquation)
    (last_hasRecord physical sameWires control saved different mask scratch reverse reverseRecord
      reverseOperator environment separate reverseEquation)

/-- Every actual trace includes both hybrid arithmetic children and both paid mask schedules. -/
lemma code_eventTrace
    (path : (code physical sameWires computed control saved different mask scratch
      forward reverse).Path) :
    (code physical sameWires computed control saved different mask scratch
      forward reverse).eventTrace path =
      (forward.eventTrace path.1.1 ++
        (Mask.phaseCode physical sameWires computed mask scratch
          (allowAllocation := allowAllocation)).eventTrace path.1.2) ++
      (reverse.eventTrace path.2.1 ++
        (Mask.negativeCode physical sameWires control saved different mask scratch
          (allowAllocation := allowAllocation)).eventTrace path.2.2) := rfl

/-- Every path pays both real arithmetic children and both full stored-mask feedback schedules. -/
lemma code_resourcePool
    (path : (code physical sameWires computed control saved different mask scratch
      forward reverse).Path) :
    (code physical sameWires computed control saved different mask scratch
      forward reverse).resourcePool path =
      (forward.resourcePool path.1.1 +
        (Mask.phaseCode physical sameWires computed mask scratch
          (allowAllocation := allowAllocation)).resourcePool path.1.2) +
      (reverse.resourcePool path.2.1 +
        (Mask.negativeCode physical sameWires control saved different mask scratch
          (allowAllocation := allowAllocation)).resourcePool path.2.2) := by
  simp only [Circuit.resourcePool, code_eventTrace, ResourcePool.ofList_append]

end

end QuantumAlg.MeasuredUncompute.Recompute.Hybrid
