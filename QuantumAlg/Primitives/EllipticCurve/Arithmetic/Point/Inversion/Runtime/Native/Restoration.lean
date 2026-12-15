/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Native.Reverse
import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Controlled

/-! # Exact paid reverse restoration with abstract native syntax and encoding -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.NativeReverse

noncomputable section

open QuantumAlg EncodedBit Execution

variable {Data : Type} (encoding : BinaryLabelEncoding Data)
  (onto : Function.Surjective encoding.encode) (physical : QubitLayout encoding.width)
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  {count : Nat} (inputs : Fin count → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)

include onto

/-- Fresh paid reverse reads the unchanged source after the real first record and restores the
complete original operator, including every phase and every dirty physical complement. -/
lemma paid_reverse_operator (chunks : List (StoredNative.Chunk encoding count))
    (store : Store ctx) (separate : ∀ index, scratch.key ∉ (inputs index).storageKeys)
    (environment : OracleModel.empty.Interpretation) (allowAllocation : Bool := true) :
    StoredNative.operator (allowAllocation := allowAllocation) (services := services)
        physical sameWires inputs scratch (StoredNative.reverseChunks chunks)
        (StoredNative.record (allowAllocation := allowAllocation) (services := services)
          physical sameWires inputs scratch chunks store).1 environment *
      StoredNative.operator (allowAllocation := allowAllocation) (services := services)
        physical sameWires inputs scratch chunks store environment = 1 := by
  rw [StoredNative.operator_matrix (allowAllocation := allowAllocation)
    physical sameWires inputs scratch (StoredNative.reverseChunks chunks) _ separate environment]
  rw [StoredNative.operator_matrix (allowAllocation := allowAllocation)
    physical sameWires inputs scratch chunks store separate environment]
  rw [StoredNative.word_reverse]
  rw [StoredNative.word_congr inputs chunks _ store (fun index =>
    StoredNative.record_other (allowAllocation := allowAllocation) physical sameWires
      inputs scratch chunks store (inputs index) (separate index))]
  simp only [StoredWordInput.nativeAt, unitaryOfEqualWires_matrix,
    ← UnitaryOperator.unitaryOperator_reindex_mul,
    programList_reverse_mul encoding onto, UnitaryOperator.unitaryOperator_reindex_one]

end

end Inversion.Runtime.NativeReverse

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
