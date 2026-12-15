/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Selected
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Table.Path
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Unitary
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Unitary.Split
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import Lean.Elab.Tactic.Omega

/-! # The complete bare lookup's arbitrary path determines one native input table -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WholeLookup

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {addressWidth wordWidth : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (source : CInputRef ctx (.fixedVector (2 ^ (addressWidth + 1)) (.unsignedWord wordWidth)))
  (frame : SelectorFrame encoding addressWidth) (target : LookupTarget frame wordWidth)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (height : Nat)

private abbrev Model :=
  ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

private def half (top : Bool) :
    Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  frame.circuit physical sameWires
    (fun label => WholeRow.code source frame target physical sameWires top label height)
    (SelectorTrie.prune addressWidth (fun _ => true))

private def halfTable (top : Bool) (path : (half (oracles := oracles) (services := services)
    source frame target physical sameWires height top).Path) :
    Fin (2 ^ addressWidth) → Fin (2 ^ wordWidth) :=
  frame.pathTableAt physical sameWires
    (fun label => WholeRow.code source frame target physical sameWires top label height)
    (fun label => WholeRow.pathWord source frame target physical sameWires top label height)
    0 (SelectorTrie.prune addressWidth (fun _ => true)) 0 (by omega) 0 (by omega) path

private def topX : UnitaryCircuit AlgorithmGate.model oracles physical.toQuantum :=
  (GateSpec.x (frame.stack ⟨0, by omega⟩)).program physical oracles

def code : Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  let placed := SelectorFrame.placedCircuit physical sameWires (topX frame physical)
  placed.seq ((half source frame target physical sameWires height false).seq
    (placed.seq (half source frame target physical sameWires height true)))

/-- The unchanged coherent selector addresses the decoded rows in the original top-bit halves. -/
def pathTable (path : (code (oracles := oracles) (services := services)
    source frame target physical sameWires height).Path) :
    Bool → Fin (2 ^ addressWidth) → Fin (2 ^ wordWidth) := by
  dsimp only [code, Circuit.Path] at path
  exact fun top =>
    if top then halfTable source frame target physical sameWires height true path.2.2.2
    else halfTable source frame target physical sameWires height false path.2.1

private lemma half_resources (top : Bool) (path : (half (oracles := oracles) (services := services)
    source frame target physical sameWires height top).Path) :
    let original := enabledLookupProgram frame physical oracles target
      (halfTable source frame target physical sameWires height top path) (fun _ => true) height
    (half source frame target physical sameWires height top).eventTrace path =
        original.eventTrace BitWord.model services ∧
      (half source frame target physical sameWires height top).eventDepth path =
        original.eventDepth BitWord.model services := by
  dsimp only [half, SelectorFrame.circuit, enabledLookupProgram, SelectorFrame.program]
  refine frame.circuitAt_resources_eq_table physical sameWires
    (fun label => WholeRow.code source frame target physical sameWires top label height)
    (fun label => WholeRow.pathWord source frame target physical sameWires top label height) 0
    (fun _ => WholeRow.nativeArm frame target physical height) ?_ ?_ _ _ _ _ _ path _ ?_
  · intro label selected
    rw [WholeRow.eventTrace_original, WholeRow.originalArm, unitaryOfEqualWires_trace]
  · intro label selected
    rw [WholeRow.eventDepth_original, WholeRow.originalArm, unitaryOfEqualWires_depth]
  · intro label _ _
    rfl

/-- Every syntactic path recovers the input table for the same native quantum trace and depth. -/
lemma resources_original (path : (code (oracles := oracles) (services := services)
    source frame target physical sameWires height).Path) :
    let original := splitLookupProgram frame physical oracles target
      (pathTable source frame target physical sameWires height path) height
    (code source frame target physical sameWires height).eventTrace path =
        original.eventTrace BitWord.model services ∧
      (code source frame target physical sameWires height).eventDepth path =
        original.eventDepth BitWord.model services := by
  dsimp only [code, Circuit.Path] at path
  have lower := half_resources source frame target physical sameWires height false path.2.1
  have upper := half_resources source frame target physical sameWires height true path.2.2.2
  have lowerTable :
      pathTable (oracles := oracles) (services := services)
        source frame target physical sameWires height path false =
      halfTable source frame target physical sameWires height false path.2.1 := rfl
  have upperTable :
      pathTable (oracles := oracles) (services := services)
        source frame target physical sameWires height path true =
      halfTable source frame target physical sameWires height true path.2.2.2 := rfl
  constructor
  · simp only [code, splitLookupProgram, Circuit.eventTrace, SelectorFrame.placedCircuit,
      lowerTable, upperTable,
      unitaryOfEqualWires_trace, SelectorFrame.native_seq_trace, topX]
    rw [lower.1, upper.1]
  · simp only [code, splitLookupProgram, Circuit.eventDepth, SelectorFrame.placedCircuit,
      lowerTable, upperTable,
      unitaryOfEqualWires_depth, SelectorFrame.native_seq_depth, topX]
    rw [lower.2, upper.2]

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WholeLookup
