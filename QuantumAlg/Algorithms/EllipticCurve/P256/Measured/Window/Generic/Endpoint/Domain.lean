/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Circuit
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Probability.Domain
import all QuantumAlg.Core.Execution.Borrowed.Support

/-! # Canonical borrowed input for both the success and resource bounds -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window

open Execution ClassicalRoutines.EllipticCurve

noncomputable section

variable (I : DomainParameters.PublicKeyInstance)

/-- Every positive caller block encodes all six canonical fields of the same public instance. -/
def endpointDomain (localState : ExecutionState (Store endpointPre) endpointPre.register) : Prop :=
  ∀ store, 0 < (localState.block store).mass →
    Input.valid (p256InputWitness I) (store.read endpointInput)

/-- A positive block of the full input projects to an admitted caller block. -/
lemma endpoint_joint_valid {R : Register} (supplied : OracleInput .empty endpointPre R)
    (valid : endpointDomain I supplied.caller.localState) :
    ∀ value, 0 < (supplied.state.block value).mass →
      Input.valid (p256InputWitness I) (value.1.read endpointInput) :=
  fun value live => valid value.1 (supplied.caller_local_mass_pos_of_joint value live)

end

end QuantumAlg.EllipticCurve.P256.Measured.Window
