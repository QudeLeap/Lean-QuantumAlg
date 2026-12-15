/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Window

/-! # Preserve a protected Store read through the three actual schoolbook window children -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma physical_window_keeps_read {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total : Nat} {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {shape : CShape}
    (bank : BankScopeProgramData params capacity rows high low ctx)
    (ports : Ports ctx total (high + low + 1)) (scratch : CWriteRef ctx (.finite 2))
    (environment : (Call.Control.model services).Environment) (modulus : ModulusSpec capacity)
    (read : CInputRef ctx shape) (legal : shape.Value → Prop)
    (resetFree : scratch.key ∉ read.storageKeys)
    (workFree : ∀ key ∈ bank.frame.workKeys, key ∉ read.storageKeys)
    (readoutFree : ∀ bit, (ports.output bit).key ∉ read.storageKeys) :
    CircuitReadSupport environment read legal
      ((actualWindowResetCode ports scratch services).seq
        ((bank.commonCode services).seq
          (liftedInverse (operations := BitWord.model) (services := services)
            (allowAllocation := true) ports))) := by
  have reset : CircuitReadSupport environment read legal
      (actualWindowResetCode ports scratch services) := by
    intro Reference History _ state kept
    exact actual_window_reset_preserves_reads read legal services environment ports scratch
      resetFree state kept
  have point := actual_common_bank_reads bank environment modulus read legal workFree
  have inverse := inverse_circuit_preserves_reads ports environment read legal readoutFree
  let compose := circuit_seq_read_support (allowAllocation := true) environment read legal
  exact compose _ _ reset (compose _ _ point inverse)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
