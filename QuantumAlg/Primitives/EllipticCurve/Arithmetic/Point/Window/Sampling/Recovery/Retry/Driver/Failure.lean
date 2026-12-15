/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Probability
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Floors

/-! # Exact residual probability for a checked run on any physical bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve Sampling Sampling.Recovery

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private lemma checked_retry_none_mass
    {base live : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    {capacity scalarWidth count : Nat} {R : Register}
    (first : Circuit (StoredWordInput.model services) base live)
    (pending : Circuit (StoredWordInput.model services) live live)
    (physical : QubitLayout count)
    (same : physical.toQuantum.wires = live.quantumLayout.wires)
    (reset : CWriteRef live (.finite 2)) (ports : VerificationPorts live capacity scalarWidth)
    (environment : (StoredWordInput.model services).Environment)
    (input : OracleInput services base R) (later : Nat) :
    let run := checkedPositive first pending physical same reset ports later
    let flag := CInputRef.storage ports.accepted.toCStorageRef
    noneProbability run environment input = ENNReal.ofReal
      (supportedRejectedMass (State.skip input.state) first (.ifBit flag (.id _) pending)
        environment (fun store => (store.read flag).toBool) later) := by
  intro run flag
  let attempts := first.seq (Circuit.forRange later (fun _ => .ifBit flag (.id _) pending))
  let tail := (fullBankReset physical same reset services).seq (packCheckedOutput services ports)
  let read := checkedOutputRead (ctx := live) (scalarWidth := scalarWidth)
  have observed := read_result_after_prefix attempts tail read .optionNone environment input
  have weight := cleanup_pack_none_weight physical same reset ports environment
    (attempts.execute environment R (State.skip input.state))
  exact observed.trans (congrArg ENNReal.ofReal weight)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
