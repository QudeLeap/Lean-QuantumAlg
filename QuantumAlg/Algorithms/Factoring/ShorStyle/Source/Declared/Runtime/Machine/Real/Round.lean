/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Index

/-!
# One actual Shor draw, observation and verification on the same caller frame

The real measured phase and both actual original reads enter the scoped
recovery program. The fourteen typed workspace entries are allocated and
released by the actual circuit. The measured phase, its finite provenance
cells, the original packed draw and the caller factor result remain live.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound

open Execution ClassicalWorkspace

noncomputable section

private abbrev fields (width : Nat) : List CShape :=
  [.canonicalResidue width, .option (.unsignedWord (2 * width + 1)),
    .product .bit (.unsignedWord (2 * width + 1)), .unsignedWord (2 * width + 1),
    .unsignedWord (2 * width + 1), .unsignedWord width, .unsignedWord (width + 1),
    .unsignedWord (width + 1), .unsignedWord (width + 1), .unsignedWord (width + 1),
    .bit, .bit, .product (.unsignedWord (width + 1)) (.unsignedWord (width + 1)),
    .unsignedWord width]

private def refs {caller ctx : RuntimeCtx .quantum} {width : Nat}
    (cells : Cells ctx (fields width)) (transport : Transport caller ctx)
    (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (parameter : CInputRef caller (ParameterShape width))
    (phase : CInputRef caller (.bits (2 * width)))
    (output : CWriteRef caller (.option (.unsignedWord width))) :
    CapacityRecovery.Refs ctx width where
  modulus := transport.liftInput modulus
  parameter := transport.liftInput parameter
  phase := transport.liftInput phase
  base := (cellAt cells 0).ref
  order := (cellAt cells 1).ref
  expandedOrder := (cellAt cells 2).ref
  zeroOrder := (cellAt cells 3).ref
  halfOrder := (cellAt cells 4).ref
  halfPower := (cellAt cells 5).ref
  adjacent := (cellAt cells 6).ref
  candidate := (cellAt cells 7).ref
  zero := (cellAt cells 8).ref
  one := (cellAt cells 9).ref
  accepted := (cellAt cells 10).ref
  acceptedRole := (cellAt cells 10).role
  upper := (cellAt cells 11).ref
  division := (cellAt cells 12).ref
  divisionRole := (cellAt cells 12).role
  resultWord := (cellAt cells 13).ref
  output := transport.liftWrite output

private def recoverBody {ctx : RuntimeCtx .quantum} {width : Nat}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (parameter : CInputRef ctx (ParameterShape width))
    (phase : CInputRef ctx (.bits (2 * width)))
    (output : CWriteRef ctx (.option (.unsignedWord width)))
    {inner : RuntimeCtx .quantum} (cells : Cells inner (fields width))
    (_ : cells.Distinct) (transport : Transport ctx inner)
    (_ : cells.TransportSeparated transport) : Circuit (CapacityQuery.model width) inner inner :=
  CapacityRecovery.code (refs cells transport modulus parameter phase output)

/-- The actual typed recovery scope reads the existing caller modulus, parameter and phase. -/
def recover {ctx : RuntimeCtx .quantum} {width : Nat}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (parameter : CInputRef ctx (ParameterShape width))
    (phase : CInputRef ctx (.bits (2 * width)))
    (output : CWriteRef ctx (.option (.unsignedWord width))) :
    Circuit (CapacityQuery.model width) ctx ctx :=
  withCells (model := CapacityQuery.model width) ctx (fields width)
    (recoverBody modulus parameter phase output)

/-- The returned factor is produced by verification on this very measured execution. -/
def code {ctx : RuntimeCtx .quantum} {width : Nat}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape width))
    (parameter : CWriteRef ctx (ParameterShape width))
    (output : CWriteRef ctx (.option (.unsignedWord width)))
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) :
    Circuit (CapacityQuery.model width) ctx (CapacityObservation.post ctx width) :=
  .seq (CapacityObservation.code ctx width wires modulus sample parameter)
    (recover (CapacityObservation.liftInput ctx width modulus)
      (CapacityObservation.liftInput ctx width (.storage parameter.toCStorageRef))
      (.storage (CapacityObservation.phaseRef ctx width).toCStorageRef)
      (CapacityObservation.liftWrite ctx width output))

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound
