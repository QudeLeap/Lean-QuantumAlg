/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Scope.Scratch.Original
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control.Record.Support

/-!
# Actual common-call controls around the fully scoped runtime EEA bank operator

One fixed record family includes the genuine scratch and constant lifetimes,
the paid runtime width selection, and both native control transfers. Its full
source read is unchanged on every Store. The original modulus support then
identifies each original quantum operator without changing any classical path.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole.Scope.Scratch

noncomputable section

open Execution EncodedBit

variable {outer : RuntimeCtx .quantum} {services : ClassicalOracleModel} {w : Nat}

/-- The same complete record family supplies each real common-call control mode. -/
lemma controlled_bank_records
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      outer.quantumLayout.wires)
    (source : CInputRef outer (.unsignedWord (w + 1)))
    (placement : Call.Control.Placement (w + 1) outer)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    ∃ records : (role : FoldPlacement.Role) → (backwards : Bool) → (mode : Call.Control.Mode) →
        Store outer → Store outer ×
          (Call.Control.code (w + 1) stream width bounded placement mode
            (code (services := services) role backwards sameWires source)).Path,
      (∀ role backwards mode store,
        (records role backwards mode store).1.read source = store.read source) ∧
      ∀ (role : FoldPlacement.Role) (backwards : Bool)
        (value : Fin (2 ^ (w + 1))) (nontrivial : 1 < value.val)
        (environment : (StoredBits.model services).Environment) (mode : Call.Control.Mode),
        Circuit.HasStoreUnitaryRecordOn (fun store => (store.read source).toNat = value.val)
          (Call.Control.code (w + 1) stream width bounded placement mode
            (code (services := services) role backwards sameWires source))
          (records role backwards mode)
          (Call.Control.operator (w + 1) stream width bounded placement mode
            (fun _ => bankExpected sameWires role backwards value nontrivial environment.quantum)
            environment) environment := by
  obtain ⟨childRecords, retained, correct⟩ := code_bank_records (services := services)
    sameWires source
  let child := fun role backwards => code (services := services) role backwards sameWires source
  refine ⟨fun role backwards mode => Call.Control.record (w + 1) stream width bounded
    placement mode (child role backwards) (childRecords role backwards), ?_, ?_⟩
  · intro role backwards mode store
    have returned := Call.Control.record_store (w + 1) stream width bounded placement mode
      (child role backwards) (childRecords role backwards) store
    exact (congrArg (fun current : Store outer => current.read source) returned).trans
      (retained role backwards store)
  intro role backwards value nontrivial environment mode
  exact Call.Control.code_hasStoreUnitaryRecordOn (w + 1) placement stream width bounded mode
    (child role backwards) (childRecords role backwards) _ environment _
    (correct role backwards value nontrivial environment)

end

end Inversion.Runtime.Whole.Scope.Scratch

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
