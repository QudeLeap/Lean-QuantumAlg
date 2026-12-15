/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Pack
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.Observation

/-! # Terminal physical cleanup preserves the actual accepted output event -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {ctx : RuntimeCtx .quantum} {layout w scalarWidth : Nat}
  {services : ClassicalOracleModel}
  (physical : QubitLayout layout) (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (scratch : CWriteRef ctx (.finite 2)) (ports : VerificationPorts ctx w scalarWidth)
  (environment : (StoredWordInput.model services).Environment)
  {R : Register} {H : Type} [Fintype H] (state : State ctx R (services.HiddenState × H))

private lemma cleanup_acceptance_separation :
    scratch.key ∉ (CInputRef.storage ports.accepted.toCStorageRef).storageKeys := by
  change ¬List.Mem scratch.key [ports.accepted.key]
  intro member
  have shape := CStorageRef.storageRef_shape_eq_of_key
    scratch.toCStorageRef ports.accepted.toCStorageRef (List.mem_singleton.mp member)
  cases shape

/-- The actual cleanup and paid output pack preserve the unaccepted mass exactly. -/
private lemma cleanup_pack_none_weight :
    let terminal := fullBankReset physical same scratch services
    let pack := packCheckedOutput services ports
    ((terminal.seq pack).execute environment R state).effectWeight (fun entry =>
      if entry.1.read (checkedOutputRead (scalarWidth := scalarWidth)) = .optionNone
      then Effect.one _ else Effect.zero _) =
    state.effectWeight (fun entry =>
      if (entry.1.read (.storage ports.accepted.toCStorageRef)).toBool = false
      then Effect.one _ else Effect.zero _) := by
  dsimp only
  rw [Circuit.execute_seq, State.effectWeight_mapHistory, packCheckedOutput_none_weight]
  let read := CInputRef.storage ports.accepted.toCStorageRef
  let terminal := fullBankReset physical same scratch services
  exact kept_read_event environment read CShape.Value.toBool false terminal state
    (fun flag => reset_preserves_borrowed environment read
      (fun value => value.toBool = flag) physical same scratch
      (cleanup_acceptance_separation scratch ports))

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
