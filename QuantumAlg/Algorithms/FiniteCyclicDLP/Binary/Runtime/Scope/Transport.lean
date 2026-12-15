/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Samples
import all QuantumAlg.Core.Execution.Classical.Retained.Cells
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum

/-! # Lift original inputs, output, and physical readouts through actual classical cells -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry}
  {outer inner : RuntimeCtx .quantum}

def Inputs.lift (inputs : Inputs geometry G outer) (transport : Transport outer inner) :
    Inputs geometry G inner :=
  ⟨transport.liftInput inputs.order, transport.liftInput inputs.generator,
    transport.liftInput inputs.target⟩

def liftReadout (transport : Transport outer inner)
    (wires : outer.quantumLayout.wires = inner.quantumLayout.wires)
    (readout : ZReadout outer) : ZReadout inner :=
  let wire := positionsOfEqualWires outer.quantumLayout inner.quantumLayout wires readout.wire
  have equal : (inner.quantumLayout.wire wire).dimension =
      (outer.quantumLayout.wire readout.wire).dimension :=
    congrArg QuantumWire.dimension
      (wireAtCorrespondingPosition outer.quantumLayout inner.quantumLayout wires readout.wire)
  ⟨wire, equal.symm ▸ transport.liftWrite readout.output⟩

lemma liftQubits (wires : outer.quantumLayout.wires = inner.quantumLayout.wires)
    (qubits : ∀ wire : Fin outer.systemCount, (outer.quantumLayout.wire wire).dimension = 2)
    (wire : Fin inner.systemCount) : (inner.quantumLayout.wire wire).dimension = 2 := by
  let coordinates := positionsOfEqualWires outer.quantumLayout inner.quantumLayout wires
  have equal := wireAtCorrespondingPosition outer.quantumLayout inner.quantumLayout wires
    (coordinates.symm wire)
  change inner.quantumLayout.wire (coordinates (coordinates.symm wire)) = _ at equal
  rw [Equiv.apply_symm_apply] at equal
  rw [equal]
  exact qubits _

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
