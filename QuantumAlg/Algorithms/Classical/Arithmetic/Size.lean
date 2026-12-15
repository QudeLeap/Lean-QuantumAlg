/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Classical.Arithmetic.AddCarry
public import QuantumAlg.Algorithms.Classical.Arithmetic.DivRem
public import QuantumAlg.Algorithms.Classical.Arithmetic.MulFull
public import QuantumAlg.Algorithms.Classical.Arithmetic.SubBorrow
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Algorithms.Classical.Arithmetic.AddCarry
import all QuantumAlg.Algorithms.Classical.Arithmetic.DivRem
import all QuantumAlg.Algorithms.Classical.Arithmetic.MulFull
import all QuantumAlg.Algorithms.Classical.Arithmetic.SubBorrow
import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Core.Execution.Circuit.Size

/-! # Static size of the literal classical arithmetic endpoints -/

namespace QuantumAlg.ClassicalEndpoints.Arithmetic

/-- Retention, the full-width addition, and their sequence are all stored. -/
public lemma AddCarry.algorithm_codeSize (width : Nat) :
    (AddCarry.algorithm width).run.code.size = 3 := by
  change (AddCarry.code width).size = 3
  rfl

/-- Retention, the full-width subtraction, and their sequence are all stored. -/
public lemma SubBorrow.algorithm_codeSize (width : Nat) :
    (SubBorrow.algorithm width).run.code.size = 3 := by
  change (SubBorrow.code width).size = 3
  rfl

/-- Retention, the actual multiplication, and their sequence are all stored. -/
public lemma MulFull.algorithm_codeSize (leftWidth rightWidth : Nat) :
    (MulFull.algorithm leftWidth rightWidth).run.code.size = 3 := by
  change (MulFull.code leftWidth rightWidth).size = 3
  rfl

/-- Retention, the actual total division, and their sequence are all stored. -/
public lemma DivRem.algorithm_codeSize (numeratorWidth divisorWidth : Nat) :
    (DivRem.algorithm numeratorWidth divisorWidth).run.code.size = 3 := by
  change (DivRem.code numeratorWidth divisorWidth).size = 3
  rfl

end QuantumAlg.ClassicalEndpoints.Arithmetic
