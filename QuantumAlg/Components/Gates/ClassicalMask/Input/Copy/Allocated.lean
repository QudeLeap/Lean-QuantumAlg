/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Input.Copy
public import QuantumAlg.Core.Execution.Classical.Workspace.Cells.Index.Keys
public import QuantumAlg.Core.Execution.Classical.Workspace.Cells.Separation
import all QuantumAlg.Components.Gates.ClassicalMask.Input.Copy
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Read

/-!
# Actual allocated copies establish values and preserve caller reads

The real allocator's distinctness and transport separation discharge every
placement premise of the native copy range. No destination value is assumed.
The existing range and record are used directly, without another program or
store interpreter. The caller-store relation is the existing relation supplied
by actual workspace entry; it is an internal invariant, not an algorithm input.
-/

namespace QuantumAlg.Gate.ClassicalMask

open Execution ClassicalWorkspace

noncomputable section

variable (gates : GateModel) (oracles : OracleModel) (services : ClassicalOracleModel)
  {outer inner : RuntimeCtx .quantum} {width : Nat}

/-- Real allocated keys establish copied values and preserve every original caller operand. -/
public lemma allocatedMaskCopies_values (inputs : Fin width → CInputRef outer .bit)
    (cells : Cells inner (copyShapes width)) (distinct : cells.Distinct)
    (transport : Transport outer inner) (separated : cells.TransportSeparated transport)
    (store : Store inner) :
    (∀ index,
      (copyInputsStep gates oracles services (fun position => transport.liftInput (inputs position))
        (workspaceBit cells) store).1.read (.storage (workspaceBit cells index).toCStorageRef) =
          store.read (transport.liftInput (inputs index))) ∧
    (∀ {shape : CShape} (observed : CInputRef outer shape),
      (copyInputsStep gates oracles services (fun position => transport.liftInput (inputs position))
        (workspaceBit cells) store).1.read (transport.liftInput observed) =
          store.read (transport.liftInput observed)) := by
  have avoids : ∀ {shape : CShape} (observed : CInputRef outer shape) (index : Fin width),
      (workspaceBit cells index).key ∉ (transport.liftInput observed).storageKeys := by
    intro shape observed index
    exact Cells.workspaceCells_transportSeparated_avoids_of_mem cells transport separated
      (workspaceCells_refAt_key_mem_keys (fun _ : Fin width => CShape.bit) cells index) observed
  constructor
  · exact (maskCopies_values gates oracles services
      (fun position => transport.liftInput (inputs position)) (workspaceBit cells)
      (workspaceCells_refAt_key_injective (fun _ : Fin width => CShape.bit) cells distinct)
      (fun written observed => avoids (inputs observed) written) store).1
  · intro shape observed
    exact maskCopies_preserves_read gates oracles services
      (fun position => transport.liftInput (inputs position)) (workspaceBit cells)
      (transport.liftInput observed) (fun index => avoids observed index) store

/-- The real workspace entry relation survives copying and identifies each copied caller bit. -/
lemma allocatedMaskCopies_readsAs (inputs : Fin width → CInputRef outer .bit)
    (cells : Cells inner (copyShapes width)) (distinct : cells.Distinct)
    (transport : Transport outer inner) (separated : cells.TransportSeparated transport)
    (caller : Store outer) (store : Store inner) (reads : transport.ReadsAs caller store) :
    (∀ index,
      (copyInputsStep gates oracles services (fun position => transport.liftInput (inputs position))
        (workspaceBit cells) store).1.read (.storage (workspaceBit cells index).toCStorageRef) =
          caller.read (inputs index)) ∧
    transport.ReadsAs caller
      (copyInputsStep gates oracles services (fun position => transport.liftInput (inputs position))
        (workspaceBit cells) store).1 := by
  have actual := allocatedMaskCopies_values gates oracles services
    inputs cells distinct transport separated store
  constructor
  · intro index
    exact (actual.1 index).trans (reads (inputs index))
  · intro shape observed
    exact (actual.2 observed).trans (reads observed)

end

end QuantumAlg.Gate.ClassicalMask
