/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Basis.Seeded.Allocation
import all QuantumAlg.Core.Execution.Basis.Seeded.Record.Cleanup
import all QuantumAlg.Core.Execution.Restart.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Pack
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reset

/-! # The checked optional result keeps the complete physical reset -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

open Execution EncodedBit ClassicalRoutines.EllipticCurve

noncomputable section

variable {ctx : RuntimeCtx .quantum} {systems width scalarWidth : Nat}
  {services : ClassicalOracleModel}
  (physical : QubitLayout systems) (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (result : CWriteRef ctx (.finite 2)) (ports : VerificationPorts ctx width scalarWidth)
  (environment : (StoredWordInput.model services).Environment)

private lemma checkedPack_seeded {R : Register} {H : Type} [Fintype H]
    (state : State ctx R (services.HiddenState × H))
    (seeded : BasisSeeded.Holds (zeroBank ctx) state) :
    BasisSeeded.Holds (zeroBank (retryOutputContext ctx scalarWidth))
      ((packCheckedOutput services ports).execute environment R state) := by
  let step (entry : Store ctx × services.HiddenState) :=
    let next := checkedOutputStep (services := services) ports entry.1
    ((next.1, entry.2), ((), next.2))
  refine BasisSeeded.retainedRecord (key := ctx.canonicalFreshKey)
    (shape := retryOutputShape scalarWidth) (fresh := ctx.canonicalFreshKey_fresh)
    (packCheckedOutput services ports) environment step ?_ (zeroBank ctx) state seeded
  intro reference history _ prior
  exact (packCheckedOutput_execute ports environment prior).trans
    (ExecutionState.executionState_mapClassical_congr _ rfl)

/-- A whole-bank reset and the paid verifier readout retain zero on every owned wire. -/
lemma checkedCleanup_reinitializedAt
    (noBorrowed : (retryOutputContext ctx scalarWidth).borrowedQuantumWires = []) :
    let output := retryOutputContext ctx scalarWidth
    Circuit.ReinitializedAt
      ((fullBankReset physical same result services).seq (packCheckedOutput services ports))
      environment (output.quantumLayout.restrictSelectedBasis output.borrowedSelectionᶜ
        (zeroBank output)) := by
  let output := retryOutputContext ctx scalarWidth
  let reset := fullBankReset physical same result services
  let pack := packCheckedOutput services ports
  refine BasisSeeded.reinitializedAt_of_holds (reset.seq pack) environment (zeroBank output)
    ?_ noBorrowed
  intro reference history _ before
  exact BasisSeeded.seq reset pack environment (zeroBank output) before
    (checkedPack_seeded ports environment _
      (fullBankReset_seeded physical same result environment before))

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
