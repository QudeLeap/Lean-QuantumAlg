/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.ProductDispatch.Member.Accounting
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Resources.General
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Parameters
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.ProductDispatch
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.ProductDispatch.Member
import all QuantumAlg.Algorithms.Factoring.RSA.Recycling.ClassicalFrame.Layout
import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases
import all QuantumAlg.Core.Execution.Selected.Product.Tag
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Execution.Trace.Composition
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.BankReset
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Round.Budget
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.SuffixResources

/-! # Full-domain native event bounds for the actual literal RSA measured member -/

namespace QuantumAlg.Factoring.RSA.Measured.ProductDispatch.Member

open Execution EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling (model resultBits)
open ShortDLP.CompiledMAU.Recycling.Measured

noncomputable section

variable [Configuration] (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N count : Nat) (input : Input N) (batch : Fin count) (index : Fin membersPerBatch)

/-- All actual native events fit the unchanged member, pack, reset and reload budget. -/
lemma general_events
    (path : (code base noQuantum N count input batch index).Path) :
    (code base noQuantum N count input batch index).resourcePool path ≤
      Resources.General.roundBudget (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
        (modulusWord N).toNat :=
  events_of_member_bound base noQuantum N count input batch index
    (Resources.General.memberBudget (shortLogBits N) (tradeoffBits N) (arithmeticBits N))
    (Resources.General.measuredGeneralMember_events (caller base N count)
      (callerEmpty base noQuantum N count) (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
      (measuredRSA_arithmeticBits_atLeastTwo input) (modulusWord N)) path

end

end QuantumAlg.Factoring.RSA.Measured.ProductDispatch.Member
