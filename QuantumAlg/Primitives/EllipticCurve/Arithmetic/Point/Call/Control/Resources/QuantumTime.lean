/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Resources
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting.QuantumTime

/-! # Actual paid control transfers retain the complete child schedule -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Control
noncomputable section
open Execution EncodedBit

def transferBound (width : Nat) : Nat :=
  2 * (width + 1) + Word.OneDirtyLayout.gateCount (width + 1) + 2

variable (capacity : Nat) {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {allowAllocation : Bool} (placement : Placement capacity ctx)

lemma native_quantumTime (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum)
    (path : (native (services := services) (allowAllocation := allowAllocation)
      capacity placement program).Path) :
    (native (services := services) (allowAllocation := allowAllocation)
      capacity placement program).quantumTime path =
        program.evaluatedEventDepth Resource.Event.quantumDuration := by
  unfold native
  change DepthExpr.depthEval Resource.Event.quantumDuration
    ((placed capacity placement program).eventDepth BitWord.model services) = _
  rw [UnitaryCircuit.unitaryCircuit_quantumDuration_classical_context]
  unfold placed
  rw [UnitaryCircuit.placeAt_evaluatedEventDepth]

lemma before_quantumTime (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (mode : Mode) :
    (before capacity stream width bounded mode).evaluatedEventDepth Resource.Event.quantumDuration ≤
      transferBound width := by
  cases mode with
  | temporary =>
      rw [before, Window.Control.prepareProgram, GateSpec.programList_quantumTime,
        Window.Control.prepareGates, List.length_append, List.length_cons, List.length_nil,
        List.length_reverse, Window.Enable.gates, Window.Enable.toggleGates_length]
      unfold transferBound
      omega
  | normal =>
      rw [before, Window.Enable.inverseProgram_quantumTime]
      unfold transferBound
      omega

lemma after_quantumTime (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (mode : Mode) :
    (after capacity stream width bounded mode).evaluatedEventDepth Resource.Event.quantumDuration ≤
      transferBound width := by
  cases mode with
  | temporary =>
      rw [after, Window.Control.restoreProgram, GateSpec.programList_quantumTime,
        Window.Control.restoreGates, List.length_append, List.length_cons, List.length_nil,
        Window.Enable.gates, Window.Enable.toggleGates_length]
      unfold transferBound
      omega
  | normal =>
      rw [after, Window.Enable.program_quantumTime]
      unfold transferBound
      omega

lemma code_quantumTime_le (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (mode : Mode)
    (body : Circuit (model services) ctx ctx allowAllocation)
    (path : (code capacity stream width bounded placement mode body).Path) :
    (code capacity stream width bounded placement mode body).quantumTime path ≤
      body.quantumTime path.2.1 + 2 * transferBound width := by
  unfold code at path ⊢
  rcases path with ⟨first, middle, last⟩
  rw [Circuit.quantumTime_seq, Circuit.quantumTime_seq, native_quantumTime, native_quantumTime]
  dsimp only [Prod.fst, Prod.snd]
  have a := before_quantumTime capacity stream width bounded mode
  have b := after_quantumTime capacity stream width bounded mode
  omega
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Control
