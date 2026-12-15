/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Classical.Model.BitWord.Execution
public import QuantumAlg.Core.Execution.Classical.Workspace.Cells.Index
public import QuantumAlg.Core.Execution.Classical.Workspace.Transport
public import QuantumAlg.Core.Execution.Store.Read
import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Core.Execution.Store
import all QuantumAlg.Core.Execution.Store.Read

/-!
# Direct native input copies for a shared parallel mask

Both callers provide structural bit operands. A runtime unsigned word is read
at its reversed MSB-first index; a packed measurement mask keeps its declared
position. Each selected operand is copied directly into one real workspace
cell. There is no intermediate packed word, transformed-value callback, or
cast between Boolean and finite-two storage.
-/

namespace QuantumAlg.Gate.ClassicalMask

open Execution ClassicalWorkspace

noncomputable section

/-- Read the logical little-endian target position from the actual MSB-first word operand. -/
public def unsignedWordInputs {ctx : RuntimeCtx .quantum} {width : Nat}
    (input : CInputRef ctx (.unsignedWord width)) (index : Fin width) : CInputRef ctx .bit :=
  .wordBitGet input index.rev

/-- Read a packed outcome at the same position used by its real measurement and target word. -/
public def packedBitsInputs {ctx : RuntimeCtx .quantum} {width : Nat}
    (input : CInputRef ctx (.bits width)) (index : Fin width) : CInputRef ctx .bit :=
  .bitsGet input index

/-- Exactly one Boolean workspace shape per eventual parallel correction leaf. -/
public def copyShapes (width : Nat) : List CShape :=
  List.ofFn fun _ : Fin width => .bit

/-- Retrieve the actual typed Boolean cell from the existing lexical allocation package. -/
public def workspaceBit {ctx : RuntimeCtx .quantum} {width : Nat}
    (cells : Cells ctx (copyShapes width)) (index : Fin width) : CWriteRef ctx .bit :=
  refAt (fun _ : Fin width => .bit) cells index

/-- One real paid copy reads its supplied operand and writes its supplied physical cell. -/
public def copyInputOp {ctx : RuntimeCtx .quantum}
    (input : CInputRef ctx .bit) (output : CWriteRef ctx .bit) :
    ClassicalOp .bit .bit ctx ctx :=
  .bit .copy ctx input output

/-- The same native copy goes directly from the transported caller to its allocated bit cell. -/
public def copyAllocatedInput {outer inner : RuntimeCtx .quantum} {width : Nat}
    (inputs : Fin width → CInputRef outer .bit)
    (transport : Transport outer inner) (cells : Cells inner (copyShapes width))
    (index : Fin width) : ClassicalOp .bit .bit inner inner :=
  copyInputOp (transport.liftInput (inputs index)) (workspaceBit cells index)

/-- An allocation-free native leaf charges the original copy instruction's own coordinate. -/
public def copyLeaf {ctx : RuntimeCtx .quantum}
    (gates : GateModel) (oracles : OracleModel) (services : ClassicalOracleModel)
    (input : CInputRef ctx .bit) (output : CWriteRef ctx .bit) :
    Circuit (.quantum gates oracles BitWord.model services) ctx ctx false :=
  .classical (BitWord.selectedApplication
    (execution := .quantum gates oracles BitWord.model services)
    (copyInputOp input output))

/-- The actual copied cell contains exactly the pre-step source value. -/
public lemma copyInputOp_reads_source {ctx : RuntimeCtx .quantum}
    (input : CInputRef ctx .bit) (output : CWriteRef ctx .bit) (store : Store ctx) :
    (store.applyOp (copyInputOp input output)).read (.storage output.toCStorageRef) =
      store.read input :=
  Store.read_applyOp_output store (copyInputOp input output)

/-- A source or spectator read is unchanged when its real key support avoids this output. -/
public lemma copyInputOp_preserves_read {ctx : RuntimeCtx .quantum} {shape : CShape}
    (input : CInputRef ctx .bit) (output : CWriteRef ctx .bit)
    (observed : CInputRef ctx shape) (separate : output.key ∉ observed.storageKeys)
    (store : Store ctx) :
    (store.applyOp (copyInputOp input output)).read observed = store.read observed :=
  Store.read_applyOp_of_not_mem_storageKeys store (copyInputOp input output) observed separate

end

end QuantumAlg.Gate.ClassicalMask
