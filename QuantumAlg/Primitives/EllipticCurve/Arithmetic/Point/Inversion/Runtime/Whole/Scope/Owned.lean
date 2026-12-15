/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Scope.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Scope.Separation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Constants.Scope.UnitaryRecord

/-!
# Arbitrary-modulus bank records through the two real constant-cell lifetimes

The original prepared record feeds both actual cleanup operations and both
workspace pops. The same fixed family retains the full input on every Store.
Its supported quantum operator is the original bankCore at any legal runtime
modulus, without a sparse representation or a prepared-state caller premise.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole.Scope

noncomputable section

open Execution EncodedBit

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {w : Nat}

/-- The genuine two-cell ownership closes the same record before any modulus is supplied. -/
lemma withConstants_bank_records
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (input : CInputRef ctx (.unsignedWord (w + 1))) (scratch : CWriteRef ctx .bit)
    (separate : scratch.key ∉ input.storageKeys) :
    ∃ records : (role : FoldPlacement.Role) → (backwards : Bool) → Store ctx →
        Store ctx × (withConstants (services := services) role backwards
          sameWires input scratch).Path,
      (∀ role backwards store,
        (records role backwards store).1.read input = store.read input) ∧
      ∀ (role : FoldPlacement.Role) (backwards : Bool)
        (value : Fin (2 ^ (w + 1))) (nontrivial : 1 < value.val)
        (environment : (StoredBits.model services).Environment),
        Circuit.HasStoreUnitaryRecordOn (fun store => (store.read input).toNat = value.val)
          (withConstants (services := services) role backwards sameWires input scratch)
          (records role backwards)
          (fun _ => bankExpected sameWires role backwards value nontrivial environment.quantum)
          environment := by
  obtain ⟨preparedRecords, retained, correct⟩ := prepared_bank_records (services := services)
    (sameWires_constants sameWires) (Constants.Scope.refs input) (scratchInConstants scratch)
    (Constants.Scope.refs_separate input) (scoped_scratch_input input scratch separate)
    (scoped_scratch_ne_plus input scratch) (scoped_scratch_ne_half input scratch)
  let program := fun role backwards => code (services := services) role backwards
    (sameWires_constants sameWires) (Constants.Scope.refs input) (scratchInConstants scratch)
  refine ⟨fun role backwards => Constants.Scope.ownedPreparedRecord input
    (program role backwards) (preparedRecords role backwards), ?_, ?_⟩
  · intro role backwards store
    exact Constants.Scope.ownedPreparedRecord_input input (program role backwards)
      (preparedRecords role backwards) store
      (retained role backwards (Constants.Scope.pushed store))
  intro role backwards value nontrivial environment
  let allowed := fun store : Store ctx => (store.read input).toNat = value.val
  let inside := fun store : Store (Constants.Scope.context ctx (w + 1)) =>
    (store.read (Constants.Scope.refs input).input).toNat = value.val
  have enters : ∀ store, allowed store → inside (Constants.Scope.pushed store) := by
    intro store fixed
    exact (congrArg CShape.Value.toNat (Constants.Scope.source_read input store)).trans fixed
  exact Constants.Scope.code_hasStoreUnitaryRecordOn input (program role backwards)
    (preparedRecords role backwards) allowed inside
    (bankExpected sameWires role backwards value nontrivial environment.quantum)
    environment (correct role backwards value nontrivial environment) enters

end

end Inversion.Runtime.Whole.Scope

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
