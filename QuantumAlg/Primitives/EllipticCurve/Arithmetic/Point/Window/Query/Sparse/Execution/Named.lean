/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Paths

/-! # Named coordinates of the actual complete division and clear records -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Inputs
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (input : Inputs capacity ctx)
    {services : ClassicalOracleModel}

def enabledDivisionOperator {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1)
    (seed : Raw capacity) (outcome : Fin (2 ^ capacity)) :
    HilbertOperator (ctx.register.prod Reference) :=
  Call.Sparse.Division.branch physical environment Reference
    (input.enabledQueryOriginal physical original paths)
    (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
      physical.sameWires (resultWord (Nat.le_refl capacity) .numerator) outcome seed) *
    input.enabledQueryOperator physical environment Reference original.1 paths

def actualDivisionRecord {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1)
    (seed : Raw capacity) (outcome : Fin (2 ^ capacity)) :=
  Call.Record.stageCompleteRecord physical.frame
    (Call.Sparse.Blocks.head physical .division) (Call.Sparse.Blocks.last physical .division)
    (physical.beforeRecord .division) (physical.tailRecord .division)
    (input.enabledQueryOriginal physical original paths)
    (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
      physical.sameWires (resultWord (Nat.le_refl capacity) .numerator) outcome seed)

def clearedDivisionOperator {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1)
    (seed : Raw capacity) (outcome : Fin (2 ^ capacity)) :
    HilbertOperator (ctx.register.prod Reference) :=
  (UnitaryOperator.prodTensor
    (physical.nativeOperator
      (Enable.inverseProgram capacity physical.stream physical.width physical.widthBound)
      environment (input.actualDivisionRecord physical original paths seed outcome).1)
    (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
      input.enabledDivisionOperator physical environment Reference original paths seed outcome

def clearedDivisionRecord {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1)
    (seed : Raw capacity) (outcome : Fin (2 ^ capacity)) :
    Store ctx × (services.HiddenState ×
      (History × (input.clearedDivisionCode physical (services := services)).Path)) :=
  let actual := input.actualDivisionRecord physical original paths seed outcome
  let last := physical.nativeRecord
    (Enable.inverseProgram capacity physical.stream physical.width physical.widthBound) actual.1
  (last.1, (actual.2.1,
    (actual.2.2.1.1, ((actual.2.2.1.2, actual.2.2.2), last.2))))

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
