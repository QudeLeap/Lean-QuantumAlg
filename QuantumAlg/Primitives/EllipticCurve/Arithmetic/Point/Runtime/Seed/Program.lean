/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Seed.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Seed.Input
import all QuantumAlg.Components.Gates.ClassicalMask.Paid
import all QuantumAlg.Components.Gates.ClassicalMask.Bank.Word

/-! # One paid seed or unseed call on the original owned Window entry -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed

noncomputable section

open Execution ClassicalWorkspace Gate.ClassicalMask

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}

/-- The actual copied low modulus bits directly select one parallel four-target correction. -/
def body (w : Nat) (input : CInputRef ctx (.unsignedWord (w + 1)))
    (target : OwnedTarget ctx 4) (cells : Cells ctx (copyShapes 4))
    (distinct : cells.Distinct) :
    Circuit (.quantum AlgorithmGate.model .empty BitWord.model services) ctx ctx :=
  .embed (ContextEmbedding.identity ctx)
    ((loadBits (model := .quantum AlgorithmGate.model .empty BitWord.model services)
      w input (workspaceBit cells)).seq
      (allocatedCorrection target cells distinct .empty BitWord.model services))

/-- The actual Window bank owns all four targets and the lexical allocator owns all copied bits. -/
def code (w : Nat) (bank : OwnedBank ctx)
    (physical : QubitLayout (Window.encoding (w + 1)).width)
    (sameBank : physical.toQuantum.wires = bank.layout.wires)
    (input : CInputRef ctx (.unsignedWord (w + 1))) :
    Circuit (.quantum AlgorithmGate.model .empty BitWord.model services) ctx ctx :=
  let target := bank.wordTarget physical sameBank
    (windowTarget (w + 1) (Nat.size_pos.mpr (Nat.zero_lt_succ w)))
    (windowTarget_distinct (w + 1) (Nat.size_pos.mpr (Nat.zero_lt_succ w)))
  withCellsWithQuantumWires
    (model := .quantum AlgorithmGate.model .empty BitWord.model services) ctx (copyShapes 4)
    fun cells distinct transport _ _ extension =>
      body (services := services) w (transport.liftInput input)
        (target.underPrefix extension) cells distinct


end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed
