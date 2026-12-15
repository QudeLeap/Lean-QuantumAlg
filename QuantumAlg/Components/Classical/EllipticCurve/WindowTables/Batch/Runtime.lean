/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Batch.Circuit

/-!
# Batch inversion from actual stored operands

The constructor takes structural counts and real storage only. Its forward
products, native coefficient computation and reverse pass are the same paid
program, including the original structural empty-batch case.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

open Execution Modular.NativePower ClassicalAlgorithms.Modular

namespace BatchFrame

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width length : Nat} (frame : BatchFrame ctx width length)

/-- The original paid batch inversion reads its actual stored modulus. -/
def runtimeCircuit (count : Nat) (fits : count < length) : Circuit model ctx ctx :=
  if count = 0 then .id ctx else
    .seq (BitWord.instruction (execution := model)
        (.wordResize width width ctx frame.one frame.work.product))
      (.seq (frame.forwardPass count fits)
        (.seq (Field.Native.Shared.coefficientIntoWord (wordRead frame.work.product)
            frame.modulus frame.work.inverse)
          (frame.reversePass count fits)))

/-- Removing the unused field parameter preserves the complete original syntax. -/
lemma batchCircuit_eq_runtimeCircuit (spec : ModulusSpec width)
    (count : Nat) (fits : count < length) :
    frame.circuit (model := model) spec count fits = frame.runtimeCircuit count fits := rfl

end BatchFrame

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables
