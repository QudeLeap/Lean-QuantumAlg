/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Native
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Code
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Mask
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Stored.Correction
import all QuantumAlg.Core.Execution.Circuit.OperationalEquiv

/-!
# The native instance of the same hybrid program retains the original execution

The two native arithmetic instructions are supplied to the common hybrid code.
For the original allocation-permitted interface, the resulting circuit differs
from the existing stored correction only in sequence parentheses. The explicit
path equivalence retains every classical output, full quantum/reference block,
native event, dependency depth and actual space peak.
-/

namespace QuantumAlg.MeasuredUncompute.Recompute.Hybrid.Native

noncomputable section

open QuantumAlg Execution EncodedBit

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {allowAllocation : Bool}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)

/-- Construct the actual native child directly on the complete existing physical context. -/
def native (body : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum) :
    Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  .unitary (StoredPhase.nativeAt physical sameWires body)

variable (compute : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum)
  (computed : EncodedBit.Word encoding width) (control : EncodedBit encoding)
  (saved : EncodedBit.Word encoding width)
  (different : ∀ index, control.wire ≠ (saved.bit index).wire)
  (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)

/-- The native backend supplies literal unitary children to the same fixed hybrid program. -/
def code : Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  Hybrid.code physical sameWires computed control saved different mask scratch
    (native physical sameWires compute (allowAllocation := allowAllocation))
    (native physical sameWires (compute.dagger (AlgorithmGate.oracleFreeAdjoints .empty))
      (allowAllocation := allowAllocation))

/-- The allocation-permitted phase schedule is literally the existing paid fixed-arm schedule. -/
lemma phaseCode_true :
    Mask.phaseCode (services := services) physical sameWires computed mask scratch
      (allowAllocation := true) = StoredPhase.code physical sameWires computed mask scratch := rfl

/-- The same two outer control flips enclose the same original full-mask paid schedule. -/
lemma negativeCode_true :
    Mask.negativeCode (services := services) physical sameWires control saved different mask scratch
      (allowAllocation := true) =
        StoredControlledPhase.code physical sameWires control saved different mask scratch := rfl

/-- Reassociation alone identifies the complete original native stored execution. -/
def code_operationalEquiv_stored :
    Circuit.OperationalEquiv
      (code (services := services) physical sameWires compute computed control saved different
        mask scratch (allowAllocation := true))
      (StoredCorrection.code physical sameWires compute computed control saved different
        mask scratch) := by
  let forward : Circuit (StoredBits.model services) ctx ctx :=
    native physical sameWires compute
  let phase : Circuit (StoredBits.model services) ctx ctx :=
    Mask.phaseCode physical sameWires computed mask scratch
  let reverse : Circuit (StoredBits.model services) ctx ctx :=
    native physical sameWires (compute.dagger (AlgorithmGate.oracleFreeAdjoints .empty))
  let negative : Circuit (StoredBits.model services) ctx ctx :=
    Mask.negativeCode physical sameWires control saved different mask scratch
  change Circuit.OperationalEquiv ((forward.seq phase).seq (reverse.seq negative))
    ((forward.seq (phase.seq reverse)).seq negative)
  exact ((Circuit.seqAssocOperationalEquiv (forward.seq phase) reverse negative).symm).trans
    ((Circuit.seqAssocOperationalEquiv forward phase reverse).append negative)

/-- Every path retains exactly the original full native and paid-classical event multiset. -/
lemma code_resourcePool_stored
    (path : (code (services := services) physical sameWires compute computed control saved
      different mask scratch (allowAllocation := true)).Path) :
    (code physical sameWires compute computed control saved different mask scratch
      (allowAllocation := true)).resourcePool path =
      (StoredCorrection.code physical sameWires compute computed control saved different
        mask scratch).resourcePool
          ((code_operationalEquiv_stored physical sameWires compute computed control saved
            different mask scratch).path path) :=
  congrArg ResourcePool.ofList
    ((code_operationalEquiv_stored physical sameWires compute computed control saved different
      mask scratch).events path)

end

end QuantumAlg.MeasuredUncompute.Recompute.Hybrid.Native
