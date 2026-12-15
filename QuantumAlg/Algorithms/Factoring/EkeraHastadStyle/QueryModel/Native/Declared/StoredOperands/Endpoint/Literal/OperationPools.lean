/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Stage.Accounting
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Selector.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse.Reset.Resources
import all QuantumAlg.Components.Classical.FirstAccepted.Direct.Resources

/-! # Literal allocations, reset and paid classical coordinates of one actual EH round -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

/-- Every original resize, bit operation and bounded native multiplication is retained. -/
lemma setupEventBudget_eq_literal (N : Nat) :
    let q := Nat.clog 2 N
    let width := Nat.clog 2 (N + 1)
    let multiply : ResourcePool (model N) :=
      ResourcePool.singleton (model := model N) (.classicalOperation (.mulFull width width)) +
        ResourcePool.singleton (model := model N)
          (.classicalOperation (.divRem (width + width) (width + 1))) +
        ResourcePool.singleton (model := model N)
          (.classicalOperation (.wordResize (width + 1) width))
    setupEventBudget N =
      ResourcePool.ofList (model := model N)
        [.classicalOperation (.wordResize q width),
          .classicalOperation (.residueEncoding .pack width),
          .classicalOperation (.wordUnary .decrement (width + 1)),
          .classicalOperation (.wordUnary .shiftRight (width + 1))] +
      (ResourcePool.singleton (model := model N)
        (.classicalOperation (.residueEncoding .unpack width)) +
        (ResourcePool.singleton (model := model N)
          (.classicalOperation (.wordUnary .copy (width + 1))) +
          (ResourcePool.singleton (model := model N)
            (.classicalOperation (.wordUnary .increment width)) +
            (ResourcePool.scale (width + 1) (multiply + multiply) +
              ResourcePool.singleton (model := model N)
                (.classicalOperation (.wordUnary .copy width)))))) := rfl

/-- The complete actual bank allowance contains one Z and one conditional X per wire. -/
lemma resetEventBudget_eq_literal (N : Nat) :
    let q := Nat.clog 2 N
    let m := q / 2 + 1
    let ell := (m + 1) / 2
    resetEventBudget N =
      ResourcePool.scale ((ell + m) + ell + q)
        (ResourcePool.singleton (model := model N) (.measurement (2 : ℕ+)) +
          ResourcePool.singleton (model := model N) (.gate .singleQubit)) := rfl

/-- The actual first-accepted tail checks and packs the independent retained factor. -/
lemma selectionEventBudget_eq_literal (N : Nat) :
    let q := Nat.clog 2 N
    Retry.selectionEventBudget N + ResourcePool.singleton (Retry.packEvent N) =
      ResourcePool.ofList (model := model N)
        [.classicalOperation (.nominalEncoding (.unpackOption q)),
          .classicalOperation (.wordUnary .copy q), .classicalOperation (.bit .copy)] +
        ResourcePool.singleton (model := model N)
          (.classicalOperation (.nominalEncoding (.packOption q))) := rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
