/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Pruning
import Lean.Elab.Tactic.Omega

/-! # The fixed selector reads each row of the original borrowed runtime table -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedLookup

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {addressWidth wordWidth : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (source : CInputRef ctx (.fixedVector (2 ^ (addressWidth + 1)) (.unsignedWord wordWidth)))
  (frame : SelectorFrame encoding addressWidth) (target : LookupTarget frame wordWidth)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx wordWidth)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes wordWidth)) (distinct : cells.Distinct)
  (height : Nat)

private abbrev Model :=
  ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

/-- Every retained leaf reads its original structural vector entry and pays for its copies. -/
def leaf (top : Bool) (address : Fin (2 ^ addressWidth)) :
    Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  MaskControlled.fromRow physical sameWires placement cells distinct
    (frame.stack ⟨addressWidth, by omega⟩) target.word.bit
    (fun bit => Ne.symm (target.outsideStack bit _)) height
    (.vectorGet source (index top address))

/-- Each half executes the existing complete low-bit selector in its original order. -/
def half (top : Bool) :
    Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  frame.circuit physical sameWires (leaf source frame target physical sameWires placement cells
    distinct height top) (SelectorTrie.prune addressWidth (fun _ => true))

private def flipTop : Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  SelectorFrame.placedCircuit physical sameWires
    ((GateSpec.x (frame.stack ⟨0, by omega⟩)).program physical oracles)

/-- The original top bit is inverted for its first half and restored before the second. -/
def code : Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  (flipTop frame physical sameWires).seq
    ((half source frame target physical sameWires placement cells distinct height false).seq
      ((flipTop frame physical sameWires).seq
        (half source frame target physical sameWires placement cells distinct height true)))

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedLookup
