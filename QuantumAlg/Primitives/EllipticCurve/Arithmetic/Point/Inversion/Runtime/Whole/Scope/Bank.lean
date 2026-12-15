/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Scope.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Scope.Record.Frame

/-!
# The complete prepared EEA record for any nontrivial runtime modulus

The mathematical operator is the original intrinsic EEA program at the
runtime modulus, placed in the actual complete bank. Only the proof operator
depends on that value. The program and its entire record family are fixed
first. Neither a sparse-complement representation nor a prime hypothesis is
required. The finite value retains the original capacity boundary.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole.Scope

noncomputable section

open Execution EncodedBit
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

variable {ctx : RuntimeCtx .quantum} {w : Nat}

/-- Proof-only complete bank operator; its adjoint refers only to the original quantum word. -/
def bankExpected
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (role : FoldPlacement.Role) (backwards : Bool)
    (value : Fin (2 ^ (w + 1))) (nontrivial : 1 < value.val)
    (environment : OracleModel.empty.Interpretation) : UnitaryOperator ctx.register :=
  let original : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical
        (ControlledResidentFrame.encoding value.val.size).width).toQuantum := match role with
    | .normal => ControlledResidentNormal.program value.val nontrivial
    | .reuse => ControlledResidentReuse.forward value.val nontrivial
  let within : value.val.size ≤ w + 1 := Nat.size_le.mpr value.isLt
  let forward : UnitaryOperator ctx.register := (unitaryOfEqualWires
    (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
    ctx.quantumLayout sameWires (bankCore within original)).matrix environment
  if backwards then star forward else forward

/-- One actual prepared record family covers all legal runtime values and both original roles. -/
lemma prepared_bank_records {services : ClassicalOracleModel}
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)
    (separate : Constants.Separate refs) (scratchInput : scratch.key ∉ refs.input.storageKeys)
    (scratchPlus : scratch.key ≠ refs.plus.key) (scratchHalf : scratch.key ≠ refs.half.key) :
    let prepared := fun role backwards =>
      (Constants.prepare (model := StoredBits.model services) refs true).seq
        (code (services := services) role backwards sameWires refs scratch)
    ∃ records : (role : FoldPlacement.Role) → (backwards : Bool) →
        Store ctx → Store ctx × (prepared role backwards).Path,
      (∀ role backwards store,
        (records role backwards store).1.read refs.input = store.read refs.input) ∧
      ∀ (role : FoldPlacement.Role) (backwards : Bool)
        (value : Fin (2 ^ (w + 1))) (nontrivial : 1 < value.val)
        (environment : (StoredBits.model services).Environment),
        Circuit.HasStoreUnitaryRecordOn (fun store => (store.read refs.input).toNat = value.val)
          (prepared role backwards) (records role backwards)
          (fun _ => bankExpected sameWires role backwards value nontrivial environment.quantum)
          environment := by
  intro prepared
  refine ⟨fun role backwards => preparedRecord (services := services)
    role backwards sameWires refs scratch, ?_, ?_⟩
  · intro role backwards store
    exact preparedRecord_input role backwards sameWires refs scratch separate scratchInput store
  intro role backwards value nontrivial environment
  exact prepared_hasStoreUnitaryRecordOn (services := services) role backwards sameWires
    refs scratch separate scratchInput scratchPlus scratchHalf value nontrivial environment

end

end Inversion.Runtime.Whole.Scope

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
