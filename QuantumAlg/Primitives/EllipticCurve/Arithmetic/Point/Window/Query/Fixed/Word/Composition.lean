/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Readout.Blocks.Execution

/-! # Replacing the tail of a measured query after its original direct reset -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word

open Execution ClassicalWorkspace Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {width lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (p : CycleParameters encoding ctx width lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wires : p.physical.toQuantum.wires = bank.layout.wires)
  (roles : ∀ i, (p.parity i).role = .workspace)
  (different : Function.Injective (fun i => (p.parity i).key))
  (results : Function.Injective (fun i => (p.output i).key))
  (separate : ∀ i, (p.output i).key ≠ p.mask.key)

attribute [local irreducible] Circuit.execute Circuit.pathFintype
attribute [local instance] Classical.decEq

variable (suffix : Circuit (Model (services := services)) ctx ctx)

def reset : Circuit (Model (services := services)) ctx ctx false :=
  (readout p results separate).directReset (resultTarget p bank wires) p.physical p.sameWires
    p.frame.result p.frame.resultDistinct

/-- Keep the original load, arithmetic action, and direct reset before the new tail. -/
def withTail (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout) :
    Circuit (Model (services := services)) ctx ctx :=
  (scopedLoad p bank wires).seq
    ((Circuit.embed (ContextEmbedding.identity ctx) (Circuit.unitary body)).seq
      ((Circuit.embed (ContextEmbedding.identity ctx) (reset p bank wires results separate)).seq
        suffix))

variable (onto : Function.Surjective encoding.encode)
  (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
  (environment : (Model (services := services)).Environment)

private def resetLaw :
    Instrument (reset p bank wires results separate) (Outcome (services := services) p)
      environment :=
  (readout p results separate).instrument (resultTarget p bank wires) p.physical p.sameWires
    p.frame.result p.frame.resultDistinct
    (bank.wordTarget_sameTargets p.physical wires p.frame.result p.frame.resultDistinct)
    environment


private def previous :
    Instrument (FixedInsertion.restore p bank wires roles different) Unit environment :=
  FixedUnlookup.instrument p.frame p.physical p.sameWires (lowTarget p bank wires)
    (ExistingBits.cells _ p.parity roles) (ExistingBits.cells_distinct _ p.parity roles different)
    (.storage p.mask.toCStorageRef) p.temporary (splitInputs p.source) environment

variable (replacement : Instrument suffix Unit environment)

private def combined : Instrument (withTail p bank wires results separate suffix body)
    (Outcome (services := services) p) environment :=
  let loaded := scopedLoadLaw p bank wires onto environment
  let native := Instrument.ofUnitaryRecord (Circuit.unitary (allowAllocation := false) body)
    environment (fun store => (store, MaskPair.unitPath body))
    (fun _ => body.matrix environment.quantum) (MaskPair.unitary_execute environment body)
  let observed := resetLaw p bank wires results separate environment
  (loaded.seq (native.embedIdentity.seq (observed.embedIdentity.seq replacement))).onOutcomes
    withUnitOutcomes

def measurement (path : (withTail (services := services) p bank wires results
    separate suffix body).Path) : Outcome (services := services) p :=
  path.2.2.1.2.1


variable (stores : ∀ store, (replacement.record store ()).1 =
    ((previous p bank wires roles different environment).record store ()).1)
  (operators : ∀ store, replacement.operator store () =
    (previous p bank wires roles different environment).operator store ())

include stores in
private lemma combined_store (store : Store ctx) (result : Outcome (services := services) p) :
    ((combined p bank wires results separate suffix onto body environment replacement).record
      store result).1 =
      ((scopedInstrument p bank wires roles different results separate onto body
        environment).record store result).1 :=
  stores (((resetLaw p bank wires results separate environment).record store result).1)

include operators in
private lemma combined_operator (store : Store ctx) (result : Outcome (services := services) p) :
    (combined p bank wires results separate suffix onto body environment replacement).operator
      store result =
      (scopedInstrument p bank wires roles different results separate onto body
        environment).operator store result := by
  let observed := resetLaw p bank wires results separate environment
  let loaded := scopedLoadLaw p bank wires onto environment
  exact congrArg (fun matrix => matrix * observed.operator store result *
    (body.matrix environment.quantum : HilbertOperator ctx.register) *
    loaded.operator store ()) (operators (observed.record store result).1)

variable (reference : Register) {History : Type} [Fintype History]
  (state : State ctx reference (services.HiddenState × History))

def retain (entry : Store ctx × (services.HiddenState × (History ×
    (withTail (services := services) p bank wires results separate suffix body).Path))) :
    Store ctx × (services.HiddenState × (History × Outcome (services := services) p)) :=
  (entry.1, (entry.2.1, (entry.2.2.1,
    measurement (services := services) p bank wires results separate suffix body
      entry.2.2.2)))

include stores operators in
/-- The actual path yields the original measurement and every original returned label. -/
lemma tail_readout_eq_original :
    ((withTail p bank wires results separate suffix body).execute
      environment reference state).mapClassical
        (retain (services := services) p bank wires results separate suffix body) =
      originalScopedReadoutExecution p bank wires roles different results separate
        body environment reference state onto := by
  refine Eq.trans ?_ (scoped_readout_eq_original_execution p bank wires roles different
    results separate body environment reference state onto)
  have same := Instrument.execute_projected_eq
    (combined p bank wires results separate suffix onto body environment replacement)
    (scopedInstrument p bank wires roles different results separate onto body environment)
    reference state
    (retain (services := services) p bank wires results separate suffix body)
    (scopedReadoutRecord (services := services) p bank wires roles different results separate
      body)
    (fun entry result => congrArg (fun store => (store, (entry.2.1, (entry.2.2, result))))
      (combined_store p bank wires roles different results separate suffix onto body environment
        replacement stores entry.1 result))
    (combined_operator p bank wires roles different results separate suffix onto
      body environment replacement operators)
  refine Eq.trans ?_ (same.trans ?_)
  · exact ExecutionState.executionState_mapClassical_congr _ rfl
  · exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word
