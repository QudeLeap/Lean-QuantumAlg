/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.Branch

/-! # The actual accepted and pending retries retain the borrowed source input -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private lemma id_keeps_legal {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (environment : model.Environment) {shape : CShape}
    (input : CInputRef ctx shape) (valid : shape.Value → Prop) :
    Nearest.KeepsLegalInput (Circuit.id (model := model) ctx) environment input valid := by
  intro R H _ state admitted returned positive
  obtain ⟨store, hidden, history, ⟨⟩⟩ := returned
  have block := Circuit.execute_id_block (allowAllocation := true) (model := model)
    (ctx := ctx) (Reference := R) environment state store hidden history
  exact admitted (store, hidden, history) (block ▸ positive)

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = [])
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params) {services : ClassicalOracleModel}
  (environment : (StoredWordInput.model services).Environment)
  (input : CInputRef base (Input.shape capacity scalarWidth))
  (witness : Input.Witness capacity scalarWidth)

private lemma later_attempt_keeps_valid :
    CircuitReadSupport environment (Borrowed base capacity scalarWidth empty input)
      (Input.valid witness)
      (laterAttempt base capacity scalarWidth empty params within odd nontrivial
        (services := services) input) := by
  rw [laterAttempt_decides]
  let original := Borrowed base capacity scalarWidth empty input
  let pending := pendingAttempt base capacity scalarWidth empty params within odd nontrivial
    (services := services) input
  have same := id_keeps_legal environment original (Input.valid witness)
  have legal := pending_attempt_keeps_valid base capacity scalarWidth empty params within odd
    nontrivial environment input witness
  have pendingKeeps :
      Nearest.KeepsLegalInput pending environment original (Input.valid witness) := by
    intro reference history available state admitted
    exact legal reference history state admitted
  have selected := ifBit_keeps_legal environment (retryAccepted base capacity scalarWidth empty)
    original (Input.valid witness) (.id _) pending same pendingKeeps
  exact verifier_read_support environment original (Input.valid witness) _ selected

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
