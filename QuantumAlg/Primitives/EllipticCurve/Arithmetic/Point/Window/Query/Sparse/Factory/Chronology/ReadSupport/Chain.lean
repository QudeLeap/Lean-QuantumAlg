/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program

/-! # Every actual child contributes to the common point-chain read invariant -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum}
  {services : ClassicalOracleModel} {allowAllocation : Bool}
  (environment : (Call.Control.model services).Environment)
  {shape : CShape} (read : CInputRef ctx shape) (valid : shape.Value → Prop)
  (code : Chain.Program.Children (Call.Control.model services) ctx allowAllocation)

private lemma chain_children_preserve_reads
    (seed : CircuitReadSupport environment read valid code.seed)
    (unseed : CircuitReadSupport environment read valid code.unseed)
    (query : ∀ atQuery, CircuitReadSupport environment read valid (code.query atQuery))
    (enable : CircuitReadSupport environment read valid code.enable)
    (clearEnable : CircuitReadSupport environment read valid code.clearEnable)
    (divide : CircuitReadSupport environment read valid code.division)
    (multiply : CircuitReadSupport environment read valid code.multiplication)
    (square : CircuitReadSupport environment read valid code.subtractSquare)
    (normal : CircuitReadSupport environment read valid code.normal)
    (clearNormal : CircuitReadSupport environment read valid code.clearNormal)
    (reflect : CircuitReadSupport environment read valid code.reflect) :
    CircuitReadSupport environment read valid code.circuit := by
  let compose := circuit_seq_read_support (allowAllocation := allowAllocation) environment read
    valid
  have differences : CircuitReadSupport environment read valid code.differences :=
    compose _ _ seed (compose _ _ (query 0) (query 1))
  have division : CircuitReadSupport environment read valid code.divide :=
    compose _ _ enable (compose _ _ divide clearEnable)
  have multiplication : CircuitReadSupport environment read valid code.multiply :=
    compose _ _ (query 2) (compose _ _ enable
      (compose _ _ square (compose _ _ normal (compose _ _ multiply clearEnable))))
  have reflection : CircuitReadSupport environment read valid code.reflection :=
    compose _ _ (query 3) (compose _ _ enable
      (compose _ _ clearNormal (compose _ _ reflect clearEnable)))
  have finish : CircuitReadSupport environment read valid code.finish :=
    compose _ _ (query 4) (compose _ _ (query 5) unseed)
  exact compose _ _ differences
    (compose _ _ division (compose _ _ multiplication (compose _ _ reflection finish)))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
