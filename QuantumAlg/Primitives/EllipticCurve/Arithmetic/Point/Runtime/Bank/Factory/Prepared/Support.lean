/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Program
import all QuantumAlg.Core.Execution.Basis.Seeded.Record
import all QuantumAlg.Core.Execution.Circuit.History
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Control

/-!
# Full physical zero support of the same paid preparation

The classical prefix returns its actual tables and sampled offset. The two
subsequent physical preparations establish the entire workspace and Window
zero beside that same Store, service, history and arbitrary Reference. No
quantum support certificate is required from the original caller.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
  (empty : base.quantumWires = [])

/-- The original complete zero label, including every workspace cell, flag and high bit. -/
def blank : Prefix w := (RuntimeWorkspace.zero w, Window.Initialization.zeroRaw (w + 1))

/-- The exact complete physical basis obtained from the shared runtime encoding. -/
def basis (label : Prefix w) : (context base w capacity baseCount empty).register.Index :=
  basisOfEqualWires (QubitLayout.canonical (prefixEncoding w).width).toQuantum
    (context base w capacity baseCount empty).quantumLayout
    (complete_wires base w capacity baseCount empty)
    ((QubitLayout.canonical _).basisEquiv.symm ((prefixEncoding w).encode label))

private lemma basis_injective :
    Function.Injective (basis base w capacity baseCount empty) := by
  intro first second same
  apply (prefixEncoding w).encode_injective
  apply (QubitLayout.canonical (prefixEncoding w).width).basisEquiv.symm.injective
  exact (basisOfEqualWires (QubitLayout.canonical (prefixEncoding w).width).toQuantum
    (context base w capacity baseCount empty).quantumLayout
    (complete_wires base w capacity baseCount empty)).injective same

/-- Both actual fresh preparations establish the complete zero on every incoming classical state. -/
lemma prepareBank_zero_supported (services : ClassicalOracleModel)
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (classicalCtx base w capacity baseCount) Reference
      (services.HiddenState × History)) :
    BasisSeeded.Holds (basis base w capacity baseCount empty (blank w))
      ((prepareBank base w capacity baseCount empty services).execute
        environment Reference state) :=
  Initialization.code_zero_supported _ w (classicalEmpty base w capacity baseCount empty)
    (windowKey base w capacity baseCount)
    (classicalCtx base w capacity baseCount).canonicalFreshKey_fresh
    (prefixKey base w capacity baseCount empty)
    (windowCtx base w capacity baseCount empty).canonicalFreshKey_fresh
    services environment Reference state

/-- The same actual paid prefix and physical preparations establish the complete zero. -/
lemma code_zero_supported (services : ClassicalOracleModel)
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape w capacity))
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History)) :
    BasisSeeded.Holds (basis base w capacity baseCount empty (blank w))
      ((code base w capacity baseCount empty services input).execute
        environment Reference state) := by
  change BasisSeeded.Holds _
    (((SmallOrder.Preparation.code (model := StoredWordInput.model services)
      baseCount input).seq (prepareBank base w capacity baseCount empty services)).execute
        environment Reference state)
  rw [Circuit.execute_seq]
  exact BasisSeeded.mapHistory _ _
    (prepareBank_zero_supported base w capacity baseCount empty services environment Reference
      ((SmallOrder.Preparation.code (model := StoredWordInput.model services)
        baseCount input).execute environment Reference state)) _

/-- A live diagonal of the actual full execution fixes every coordinate of its physical label. -/
lemma code_supported_label (services : ClassicalOracleModel)
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape w capacity))
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (returned) (label : Prefix w) (reference : Reference.Index)
    (nonzero : (((code base w capacity baseCount empty services input).execute
      environment Reference state).block returned).matrix
        (basis base w capacity baseCount empty label, reference)
        (basis base w capacity baseCount empty label, reference) ≠ 0) :
    label = blank w := by
  by_contra different
  apply nonzero
  exact BasisSeeded.block_diagonal_zero _ _
    (code_zero_supported base w capacity baseCount empty services input environment
      Reference state) returned _
    (fun same => different (basis_injective base w capacity baseCount empty same)) reference

/-- N is zero in the full actual initial label, independently of arithmetic domain. -/
lemma blank_normal : (Window.Control.normalBit (w + 1)).get (blank w).2 = false := rfl

end
end Factory.Prepared
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
