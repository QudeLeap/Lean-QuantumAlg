/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Instrument
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Exact
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Load.Operator
import all QuantumAlg.Core.Execution.Instrument.Recorded

/-! # Release the paid copy bank before the query's unchanged arithmetic context -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution Execution.ClassicalWorkspace Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {wordWidth lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wholeBank : parameters.physical.toQuantum.wires = bank.layout.wires)
  (parityRoles : ∀ index, (parameters.parity index).role = .workspace)
  (parityDistinct : Function.Injective (fun index => (parameters.parity index).key))
  (outputDistinct : Function.Injective (fun index => (parameters.output index).key))
  (outputSeparate : ∀ index, (parameters.output index).key ≠ parameters.mask.key)

private def scopedLoad : Circuit (Model (services := services)) ctx ctx :=
  FixedLookup.scopedCode parameters.source parameters.lookup
    (parameters.frame.cycleTarget parameters.lookup parameters.outsideAddress
      parameters.outsideStack)
    parameters.physical parameters.sameWires (resultTarget parameters bank wholeBank)
    parameters.height

/-- Each query uses the same scratch capacity in its own sequential lexical lifetime. -/
def scopedCircuit (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout) :
    Circuit (Model (services := services)) ctx ctx :=
  (scopedLoad parameters bank wholeBank).seq
    ((Circuit.embed (ContextEmbedding.identity ctx) (Circuit.unitary body)).seq
      (.embed (ContextEmbedding.identity ctx)
        (unlookup parameters bank wholeBank parityRoles parityDistinct outputDistinct
          outputSeparate)))

private def scopedLoadLaw (onto : Function.Surjective encoding.encode)
    (environment : (Model (services := services)).Environment) :
    Instrument (scopedLoad parameters bank wholeBank) Unit environment := by
  let target := parameters.frame.cycleTarget parameters.lookup
    parameters.outsideAddress parameters.outsideStack
  let placed := resultTarget parameters bank wholeBank
  have matching (index : Fin wordWidth) : (placed.layout.wire (placed.position index)).identity =
      (parameters.physical.toQuantum.wire (target.word.bit index).wire).identity :=
    congrArg QuantumWire.identity ((bank.wordTarget_sameTargets parameters.physical wholeBank
      parameters.frame.result parameters.frame.resultDistinct index).symm)
  have actual := FixedLookup.scopedCode_execute (services := services) onto parameters.source
    parameters.lookup target parameters.physical parameters.sameWires placed parameters.height
    parameters.covered matching environment
  exact Instrument.ofUnitaryRecord (scopedLoad parameters bank wholeBank) environment
    (fun store => (store, Classical.choose actual store))
    (fun store => (parameters.observedLoader store).matrix environment.quantum)
    (Classical.choose_spec actual)

/-- The real copy scope releases its bank before the original-body action and measured tail. -/
def scopedInstrument (onto : Function.Surjective encoding.encode)
    (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (environment : (Model (services := services)).Environment) :
    Instrument (scopedCircuit parameters bank wholeBank parityRoles parityDistinct outputDistinct
      outputSeparate body) (Outcome (services := services) parameters) environment :=
  let loaded := scopedLoadLaw parameters bank wholeBank onto environment
  let native := Instrument.ofUnitaryRecord (Circuit.unitary (allowAllocation := false) body)
    environment (fun store => (store, MaskPair.unitPath body))
      (fun _ => body.matrix environment.quantum)
    (MaskPair.unitary_execute environment body)
  let restored := unlookupLaw parameters bank wholeBank parityRoles parityDistinct outputDistinct
    outputSeparate environment
  (loaded.seq (native.embedIdentity.seq restored.embedIdentity)).onOutcomes withUnitOutcomes

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
